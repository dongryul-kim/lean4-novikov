#!/usr/bin/env bash
set -euo pipefail

blueprint_args=()
if [[ $# -eq 1 && $1 == --pdf ]]; then
  # Adding the table of contents can move pages on the second pass.
  blueprint_args=(--pdf --pdf-runs 3)
elif (( $# )); then
  echo "Usage: $0 [--pdf]" >&2
  exit 2
fi

repository="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repository"
source "$repository/scripts/with_lean_lock.sh"
novikov_acquire_lean_lock

step() {
  printf '\n==> %s\n' "$1"
}

step "Check direct imports and environment-linter coverage"
python3 scripts/check_imports.py

step "Run the Python tests"
python3 -m unittest discover -s test

step "Build all Lean sources with warnings treated as errors"
failed=0
if ! lake build --wfail Novikov Novikov.All; then
  # Keep the failure, but still report test and lint results if only warnings
  # blocked the strict build. Never run those checks against stale imports.
  failed=1
  step "Check that all imports built successfully before continuing"
  lake build Novikov.All
fi

step "Compile the public API smoke tests"
lake lean test/RootSmoke.lean -- -DwarningAsError=true
lake lean test/LinearAlgebraSmoke.lean -- -DwarningAsError=true
lake lean test/APISmoke.lean -- -DwarningAsError=true
lake lean test/SubstitutionSmoke.lean -- -DwarningAsError=true
lake lean test/OneVarSmoke.lean -- -DwarningAsError=true
lake lean test/DescentSmoke.lean -- -DwarningAsError=true

step "Check the main descent results for direct or inherited sorryAx dependencies"
# Use the lock already held here and keep the audit import out of RootSmoke.
lake build +Mathlib.Util.AssertNoSorry:elabArts
lake env lean --stdin <<'LEAN'
import Mathlib.Util.AssertNoSorry
import Novikov

assert_no_sorry Novikov.Descent.vectToNovikovDescent_isEquivalence_real
assert_no_sorry Novikov.Descent.vectToNovikovDescent_essSurj
assert_no_sorry Novikov.Descent.vectToNovikovDescent_isEquivalence
assert_no_sorry Novikov.Descent.vectToNovikovDescentEquivalence
LEAN

step "Render the Verso blueprint and check its graph and formalization status"
(cd blueprint && lake exe vbp build "${blueprint_args[@]}")

step "Check all rendered blueprint formulas with KaTeX"
python3 scripts/check_blueprint_math.py

step "Run project environment linters"
lake lint

if ((failed)); then
  printf '\nThe warning-as-error build failed.\n' >&2
  exit 1
fi
printf '\nAll project checks passed.\n'
