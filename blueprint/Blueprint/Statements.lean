module

public meta import VersoBlueprint.Informal.Block
public meta import VersoBlueprint.Informal.Block.Config
public meta import VersoBlueprint.Informal.ExternalCode.Data
public meta import VersoBlueprint.Informal.UseConfig
public meta import VersoBlueprint.LabelNameParsing
public meta import VersoBlueprint.Source.Metadata

/-!
# Multiline statement metadata

Verso requires each directive header to fit on one line. Use its `%%%` syntax for long
lists of declaration names and dependencies, then delegate to the standard Blueprint directives.
-/

public meta section

open Lean Verso Doc Elab
open Informal

namespace Blueprint

private def withReferences (expand : DirectiveExpanderOf Informal.Config) :
    DirectiveExpanderOf Informal.Config := fun cfg body => do
  unless cfg.externalCode.isEmpty && cfg.invalidExternalCode.isEmpty && cfg.metadataUses.isEmpty do
    throwError "put lean and uses in the metadata block, not the directive header"
  let metadata ← Source.Metadata.splitLeadingMetadata body
  let some fields := metadata.term? | throwError "expected statement metadata"
  let `({ lean := [$refs:ident,*], uses := [$deps:str,*] }) := fields
    | throwErrorAt fields "expected lean := [declarations], uses := [labels]"
  if refs.getElems.isEmpty then
    throwErrorAt fields "each statement needs at least one Lean declaration"
  let names := refs.getElems.map (·.getId.toString)
  let (externalCode, invalidExternalCode) :=
    ExternalCode.parseExternalCodeList (some (String.intercalate ", " names.toList))
  let metadataUses := UseConfig.refsForLabels (deps.getElems.map fun d =>
    LabelNameParsing.parse d.getString) {}
  expand { cfg with externalCode, invalidExternalCode, metadataUses } metadata.body

/-- Blueprint definition with multiline references. -/
@[directive] def defn := withReferences Informal.«definition»

/-- Blueprint lemma with multiline references. -/
@[directive] def lem := withReferences Informal.lemma_

/-- Blueprint proposition with multiline references. -/
@[directive] def prop := withReferences Informal.«proposition»

/-- Blueprint theorem with multiline references. -/
@[directive] def thm := withReferences Informal.«theorem»

end Blueprint
