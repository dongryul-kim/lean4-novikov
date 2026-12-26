#!/usr/bin/env bash
set -euo pipefail

repository="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repository"

clean_build=false
files=()
baseline=""
output_dir=""
threshold="${PROFILER_THRESHOLD_MS:-500}"

usage() {
  cat <<'EOF'
Usage: scripts/profile.sh [--file PATH]... [--clean-build] [--output DIR] [--baseline DIR]

Re-elaborate the default hotspots or just the selected Novikov/*.lean files
with Lean's profiler. Repeat --file for a subset. With --clean-build, first
clean only the Novikov package and time a complete project build.

Logs, summary.md and timings.tsv go below .profiles/ by default. Use a fresh
output directory. Only --baseline compares against a previous matching run.

Set PROFILER_THRESHOLD_MS to change the profiler reporting threshold (default:
500 ms).
EOF
}

while (($#)); do
  case "$1" in
    --file)
      [[ $# -ge 2 ]] || { echo "--file requires a path" >&2; exit 2; }
      files+=("${2#./}")
      shift 2
      ;;
    --baseline)
      [[ $# -ge 2 && -s "$2/metadata.txt" && -s "$2/timings.tsv" ]] || {
        echo "--baseline requires a run directory with metadata.txt and timings.tsv" >&2
        exit 2
      }
      baseline="$2"
      shift 2
      ;;
    --clean-build)
      clean_build=true
      shift
      ;;
    --output)
      [[ $# -ge 2 ]] || { echo "--output requires a directory" >&2; exit 2; }
      output_dir="$2"
      shift 2
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      echo "unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if ((${#files[@]} == 0)); then
  files=(
    Novikov/Descent/Isocrystal/PullbackFrobenius.lean
    Novikov/Descent/Recovery/Diagram.lean
    Novikov/Descent/AlgClosed/Triangular.lean
    Novikov/Descent/FullFaithful.lean
    Novikov/Descent/Product/FixedSections.lean
    Novikov/Descent/Product/FullFaithful.lean
  )
fi

declare -A seen=()
for file in "${files[@]}"; do
  if [[ ! "$file" =~ ^Novikov(/[[:alnum:]_]+)*\.lean$ || ! -f "$file" ]]; then
    echo "expected a repository-relative Novikov source file: $file" >&2
    exit 2
  fi
  if [[ -n "${seen[$file]:-}" ]]; then
    echo "duplicate file: $file" >&2
    exit 2
  fi
  seen[$file]=1
done

source "$repository/scripts/with_lean_lock.sh"
novikov_acquire_lean_lock

if [[ -z "$output_dir" ]]; then
  output_dir=".profiles/$(date -u +%Y%m%dT%H%M%SZ)"
fi
mkdir -p -- "$output_dir"
timings="$output_dir/timings.tsv"
if [[ -e "$timings" ]]; then
  echo "refusing to overwrite $timings; use a fresh output directory" >&2
  exit 2
fi

{
  printf 'timestamp_utc=%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  printf 'git_commit=%s\n' "$(git rev-parse HEAD)"
  if git diff --quiet && git diff --cached --quiet; then
    printf 'tracked_tree=clean\n'
  else
    printf 'tracked_tree=dirty\n'
  fi
  printf 'lean=%s\n' "$(lean --version | head -1)"
  printf 'lake=%s\n' "$(lake --version | head -1)"
  printf 'manifest=%s\n' "$(git hash-object lake-manifest.json)"
  printf 'lakefile=%s\n' "$(git hash-object lakefile.toml)"
  printf 'host=%s\n' "$(uname -n)"
  printf 'kernel=%s\n' "$(uname -srmo)"
  printf 'processors=%s\n' "$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo unknown)"
  printf 'profiler_threshold_ms=%s\n' "$threshold"
} > "$output_dir/metadata.txt"

run_timed() {
  local log="$1"
  shift
  printf '\n==> %s\n' "$*"
  printf '$'
  printf ' %q' "$@"
  printf '\n'
  local TIMEFORMAT=$'wall_seconds=%R\nuser_seconds=%U\nsystem_seconds=%S'
  local status=0
  { time "$@"; } > "$log" 2>&1 || status=$?
  if ((status != 0)); then
    cat "$log" >&2
    return "$status"
  fi
  tail -n 35 "$log"
}

if [[ "$clean_build" == true ]]; then
  printf '\n==> Cleaning Novikov package build artifacts\n'
  lake clean Novikov
  run_timed "$output_dir/clean-build.log" lake build --wfail
fi

for file in "${files[@]}"; do
  module="${file%.lean}"
  name="${module//\//__}"
  # Bring imports up to date outside the timed run. Use Lake's project options
  # for the measured elaboration, not the standalone compiler defaults.
  lake build "+${module//\//.}:deps"
  run_timed "$output_dir/$name.log" \
    lake lean "$file" -- -Dprofiler=true -Dprofiler.threshold="$threshold"
done

metric() {
  local pattern="$1"
  local log="$2"
  local result
  result="$(grep -F "$pattern" "$log" | tail -1 | awk '{print $NF}' || true)"
  printf '%s' "${result:---}"
}

summary="$output_dir/summary.md"
printf 'file\twall_seconds\ttactic_execution\ttype_checking\ttypeclass_inference\n' > "$timings"
{
  echo "# Lean profile summary"
  echo
  echo 'Machine and toolchain details are in `metadata.txt`; full profiler output is in the adjacent logs.'
  echo
  if [[ "$clean_build" == true ]]; then
    clean_wall="$(grep '^wall_seconds=' "$output_dir/clean-build.log" | tail -1 | cut -d= -f2)"
    printf 'clean-build\t%s\t\t\t\n' "${clean_wall/,/.}" >> "$timings"
    printf -- '- Clean project build: **%s s** wall time.\n\n' "$clean_wall"
  fi
  echo '| File | Wall time | Tactic execution | Type checking | Typeclass inference |'
  echo '| --- | ---: | ---: | ---: | ---: |'
  for file in "${files[@]}"; do
    name="${file%.lean}"
    name="${name//\//__}"
    log="$output_dir/$name.log"
    wall="$(grep '^wall_seconds=' "$log" | tail -1 | cut -d= -f2)"
    tactic="$(metric $'\ttactic execution ' "$log")"
    checking="$(metric $'\ttype checking ' "$log")"
    typeclass="$(metric $'\ttypeclass inference ' "$log")"
    printf '%s\t%s\t%s\t%s\t%s\n' \
      "$file" "${wall/,/.}" "$tactic" "$checking" "$typeclass" >> "$timings"
    printf '| `%s` | %s s | %s | %s | %s |\n' \
      "$file" "$wall" "$tactic" "$checking" "$typeclass"
  done
} > "$summary"

printf '\nProfile run complete: %s\n' "$output_dir"
cat "$summary"

if [[ -n "$baseline" ]]; then
  python3 scripts/compare_profiles.py -- "$baseline" "$output_dir"
fi
