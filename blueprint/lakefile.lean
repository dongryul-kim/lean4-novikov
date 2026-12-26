import Lake

open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @
  "c244a3cf56876a49cc5268709a9397b2c5aefd07"
require Novikov from ".."

package Blueprint where
  -- Reuse the library's Mathlib checkout and cache, without adding Verso to its manifest.
  packagesDir := "../.lake/packages"
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`weak.verso.blueprint.project, "Novikov"⟩,
    ⟨`weak.verso.blueprint.subNumberingPrefix, "first"⟩,
    ⟨`weak.verso.blueprint.foldCodeBlocks, true⟩,
    ⟨`weak.verso.blueprint.externalCode.strictResolve, true⟩,
    ⟨`weak.verso.blueprint.policies,
      "[{\"kind\":\"formalization\",\"sourceOrigin\":\"Novikov\",\"sourceFormat\":\"verso\",\
      \"targetOrigin\":\"Novikov\",\"targetFormat\":\"lean\"}]"⟩
  ]

@[default_target]
lean_lib Blueprint
