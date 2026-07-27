#!/usr/bin/env bash
set -euo pipefail

repository="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repository"

step() {
  printf '\n==> %s\n' "$1"
}

step "Check direct-import policy"
python3 scripts/check_imports.py

step "Build Lean sources with warnings treated as errors"
lake build --wfail

step "Lint the blueprint and generate blueprint/lean_decls"
python3 blueprint/lint.py

step "Check declarations referenced by the blueprint"
lake exe checkdecls blueprint/lean_decls

step "Run project environment linters"
lake lint

printf '\nAll project checks passed.\n'
