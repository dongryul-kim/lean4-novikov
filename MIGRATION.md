# Lean API migration

The `Novikov` import still exports the main theorem `Novikov.Descent.vectToNovikovDescent_isEquivalence`.
Use the replacements below for the renamed definitions. Theorem names are unchanged.
For structure literals and field notation on `NovikovIsocrystal`, replace `F_M` with `frobeniusEquiv`.

## Module boundaries

Use `import Novikov` for the descent theorem and `import Novikov.All` for every API.
In a `module`, use `public import` when re-exporting the API and import proof tactics
such as `Mathlib.Tactic.Linarith` directly. The ring-equivalence inverse-pair instances
for `toRingHom` are scoped to `Novikov.Miscellany`. Use `open scoped Novikov.Miscellany`
if you need the instances without opening the namespace.

The numbered `instAlgebraR₁RealCR₂_*` and `instAlgebraR₁RealCR₃_*` were generated names
for local instances. For `π₂` and `ρ₃`, activate `Novikov.Descent.instAlgebraR₁RealCR₂`
and `Novikov.Descent.instAlgebraR₁RealCR₃` locally. For `π₁` and `ρ₂`, use
`Novikov.Descent.instAlgebraRealCπ₁` and `Novikov.Descent.instAlgebraRealCρ₂` instead.

Use the application lemmas `piUniformIntoFree_apply` and `piUniformFromFree_apply`
instead of unfolding the private choices of bases for the individual fibers.

## Renamed declarations

| Previous declaration | Replacement |
| --- | --- |
| `Novikov.Descent.Abstract.constantDescentDatumFunctor_fullyFaithful` | `Novikov.Descent.Abstract.constantDescentDatumFunctorFullyFaithful` |
| `Novikov.Descent.Abstract.constantDescentDatum_baseChangeIso` | `Novikov.Descent.Abstract.constantDescentDatumBaseChangeIso` |
| `Novikov.Descent.Abstract.constantDescentDatum_dual` | `Novikov.Descent.Abstract.constantDescentDatumDual` |
| `Novikov.Descent.Abstract.constantDescentDatum_internalHom` | `Novikov.Descent.Abstract.constantDescentDatumInternalHom` |
| `Novikov.Descent.Abstract.pullbackMap_12` | `Novikov.Descent.Abstract.pullbackMap₁₂` |
| `Novikov.Descent.Abstract.pullbackMap_13` | `Novikov.Descent.Abstract.pullbackMap₁₃` |
| `Novikov.Descent.Abstract.pullbackMap_23` | `Novikov.Descent.Abstract.pullbackMap₂₃` |
| `Novikov.Descent.FM3_13` | `Novikov.Descent.fm3Face13` |
| `Novikov.Descent.FM3_23` | `Novikov.Descent.fm3Face23` |
| `Novikov.Descent.descentToIsocrystal_baseChangeIso` | `Novikov.Descent.descentToIsocrystalBaseChangeIso` |
| `Novikov.Descent.descentToIsocrystal_comp_vectToNovikovDescent_iso` | `Novikov.Descent.descentToIsocrystalCompVectToNovikovDescentIso` |
| `Novikov.Descent.descentToIsocrystal_fullyFaithful` | `Novikov.Descent.descentToIsocrystalFullyFaithful` |
| `Novikov.Descent.descentToIsocrystal_vectToNovikovDescent_obj_iso` | `Novikov.Descent.descentToIsocrystalVectToNovikovDescentObjIso` |
| `Novikov.Descent.extract_t_degree_zero` | `Novikov.Descent.extractTDegreeZero` |
| `Novikov.Descent.novikovDescent_baseChangeCompIso` | `Novikov.Descent.novikovDescentBaseChangeCompIso` |
| `Novikov.Descent.vectToNovikovDescent_baseChangeIso` | `Novikov.Descent.vectToNovikovDescentBaseChangeIso` |
| `Novikov.Descent.vectToNovikovDescent_equivalence` | `Novikov.Descent.vectToNovikovDescentEquivalence` |
| `Novikov.Descent.vectToNovikovDescent_equivalence_algClosed` | `Novikov.Descent.vectToNovikovDescentEquivalenceAlgClosed` |
| `Novikov.Descent.vectToNovikovDescent_equivalence_prod_algClosed` | `Novikov.Descent.vectToNovikovDescentEquivalenceProdAlgClosed` |
| `Novikov.Descent.vectToNovikovDescent_equivalence_real` | `Novikov.Descent.vectToNovikovDescentEquivalenceReal` |
| `Novikov.Descent.vectToNovikovDescent_equivalence_reduced` | `Novikov.Descent.vectToNovikovDescentEquivalenceReduced` |
| `Novikov.Descent.vectToNovikovDescent_fullyFaithful` | `Novikov.Descent.vectToNovikovDescentFullyFaithful` |
| `Novikov.Miscellany.baseChange_along` | `Novikov.Miscellany.baseChangeAlong` |
| `Novikov.Miscellany.baseChange_assoc` | `Novikov.Miscellany.baseChangeAssoc` |
| `Novikov.Miscellany.baseChange_assoc_eq` | `Novikov.Miscellany.baseChangeAssocOfEq` |
| `Novikov.NovikovIsocrystal.F_M` | `Novikov.NovikovIsocrystal.frobeniusEquiv` |
| `Novikov.NovikovIsocrystal.rankOneTwist_one_iso_const` | `Novikov.NovikovIsocrystal.rankOneTwistOneIsoConst` |
| `Novikov.NovikovIsocrystal.vectToNovIsoc_fullyFaithful` | `Novikov.NovikovIsocrystal.vectToNovIsocFullyFaithful` |
| `Novikov.S_zero_submodule` | `Novikov.constantTermSubmodule` |
| `Novikov.constIsocrystal_to_realSeries` | `Novikov.NovikovIsocrystal.constIsocrystalToRealSeries` |
| `Novikov.novikovModule_base_change_equiv` | `Novikov.novikovModuleBaseChangeEquiv` |
