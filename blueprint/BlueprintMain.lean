-- A non-module entry point gives the renderer access to proof bodies and declaration ranges.
import Lean.Elab.Command
import Lean.Util.SCC
import VersoManual
import VersoBlueprint.Environment
import VersoBlueprint.Informal.Block
import VersoBlueprint.PreviewManifest
import VersoBlueprint.RenderModel
import Blueprint

open Verso Doc
open Verso.Genre Manual
open Informal.PreviewManifest

-- Check the author's edges before Verso coalesces repetitions and suppresses self-edges.
run_cmd do
  let state ← Lean.Elab.Command.liftCoreM Informal.Environment.resolvedState
  for (label, node) in state.nodeRegistrations do
    for registration in node.registrations do
      let targets := registration.uses.map (·.target.node)
      if targets.contains label then
        throwError "{label} depends on itself"
      unless targets.toList.Nodup do
        throwError "duplicate dependency in {label}: {targets}"

/-- The published nodes must be fully formalized and form a DAG rooted at the two proofs. -/
private def checkSite (expected : Nat) : BlueprintExtraStep := fun site => do
  let some files := site.previewFiles? | throw <| IO.userError "missing blueprint manifest"
  let manifest := files.manifest
  unless manifest.nodes.size == expected do
    throw <| IO.userError s!"published {manifest.nodes.size} of {expected} blueprint nodes"
  for row in manifest.nodes do
    unless row.assessment.any (·.isComplete) && row.completion.any (·.complete) do
      throw <| IO.userError s!"incomplete formalization: {row.label}"
  let (rows, missing) := manifest.mapNodeDependencies fun row _ deps =>
    (row.label, deps.toList.map Prod.fst)
  unless missing.isEmpty do
    throw <| IO.userError s!"unknown blueprint dependencies: {missing}"
  let graph : Lean.NameMap (List Lean.Name) := rows.foldl (fun g (n, ds) => g.insert n ds) {}
  let roots := [`«thm:novikov_descent_equivalence», `«thm:direct_descent_equivalence»]
  for root in roots do
    unless graph.contains root do
      throw <| IO.userError s!"missing main theorem: {root}"
    if rows.any (fun (_, deps) => deps.contains root) then
      throw <| IO.userError s!"{root} must be a root of the dependency graph"
  -- The two proofs share prerequisites, but neither depends on the other.
  let components := Lean.SCC.scc roots (fun n => graph.getD n [])
  for component in components do
    unless component.length == 1 do
      throw <| IO.userError s!"dependency cycle: {component}"
  let reachable := components.flatten
  for row in manifest.nodes do
    unless reachable.contains row.label do
      throw <| IO.userError s!"{row.label} is not used by either proof of Novikov descent"

/-- Generate the manual, checking the rendered graph before publishing the site. -/
def main (args : List String) : IO UInt32 := do
  let doc := Informal.BlueprintDocument.capture (%doc Blueprint)
  let impls : ExtensionImpls := by exact extension_impls%
  let some block := impls.getBlock? ``Informal.Block.informal
    | throw <| IO.userError "missing Blueprint block extension"
  -- Let TeX stretch lines around long formulas and keep front-matter PDF anchors unique.
  let preamble := block.preamble ++
    ["\\setlength{\\emergencystretch}{7em}", "\\hypersetup{hypertexnames=false}"]
  let impls := impls.insertBlock ``Informal.Block.informal { block with preamble }
  let css ← IO.FS.readFile "theme.css"
  let js ← IO.FS.readFile "theme.js"
  blueprintMainWithPreviewData doc.text args impls
    (config := {
      htmlDepth := 1
      extraCssFiles := { { filename := "novikov-theme.css", contents := ⟨css⟩ } }
      extraJsFiles := { { filename := "novikov-theme.js", contents := ⟨js⟩, sourceMap? := none } }
    })
    (model := doc.model)
    (extraSteps := [checkSite doc.model.nodes.size])
