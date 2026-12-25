#!/usr/bin/env bash
# Serialize explicit Lean checks that use this wrapper or source this helper.

novikov_acquire_lean_lock() {
  local repository lock_fd status=0
  repository="$(cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)" || return
  mkdir -p -- "$repository/.lake" || return
  # Keep the descriptor open across exec. Never unlink the file: contenders
  # must always lock the same inode, and the kernel releases the lock on exit.
  exec {lock_fd}<>"$repository/.lake/lean-check.lock" || return
  flock --nonblock --conflict-exit-code 75 "$lock_fd" || status=$?
  if ((status != 0)); then
    exec {lock_fd}>&-
    if ((status == 75)); then
      printf 'Another Lean check is running in %s. Retry after it finishes.\n' "$repository" >&2
    fi
  fi
  return "$status"
}

if [[ "${BASH_SOURCE[0]}" == "$0" ]]; then
  set -euo pipefail
  if (($# == 0)); then
    printf 'Usage: %s <command> [args...]\n' "$0" >&2
    exit 2
  fi
  novikov_acquire_lean_lock
  exec "$@"
fi
