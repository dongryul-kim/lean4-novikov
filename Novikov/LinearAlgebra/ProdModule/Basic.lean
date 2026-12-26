module

public import Novikov.LinearAlgebra.ProdModule.Tensor
public import Novikov.LinearAlgebra.Projective -- shake: keep (bundled product)
public import Novikov.LinearAlgebra.Projective.BaseChange
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free -- shake: keep (finrank_le_iff_exists_linearMap)

/-!
# Uniformly bounded products of finite projective modules

This file chooses finite-free splittings for uniformly bounded products of
finite-dimensional vector spaces and packages those products as finite projective
modules over the product ring.
-/

@[expose] public section

open LinearMap CategoryTheory

namespace Novikov.LinearAlgebra

section UniformProduct

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : I → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module (K i) (P i)]
variable [∀ i, Module.Finite (K i) (P i)]
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i) ≤ N)

include hN in
private lemma exists_fiberSplit (i : I) :
    ∃ (f : P i →ₗ[K i] (Fin N → K i)) (g : (Fin N → K i) →ₗ[K i] P i),
      g.comp f = LinearMap.id := by
  have h : Module.finrank (K i) (P i) ≤ Module.finrank (K i) (Fin N → K i) := by
    rw [Module.finrank_fin_fun]
    exact hN i
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨f, f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)⟩

private noncomputable def fiberIntoFree (i : I) : P i →ₗ[K i] (Fin N → K i) :=
  (exists_fiberSplit K P N hN i).choose

private noncomputable def fiberFromFree (i : I) : (Fin N → K i) →ₗ[K i] P i :=
  (exists_fiberSplit K P N hN i).choose_spec.choose

private lemma fiberFromFree_comp_fiberIntoFree (i : I) :
    (fiberFromFree K P N hN i).comp (fiberIntoFree K P N hN i) = LinearMap.id :=
  (exists_fiberSplit K P N hN i).choose_spec.choose_spec

/-- The split injection from a product of uniformly bounded finite-dimensional
fibers into a finite free module over the product ring. -/
@[no_expose]
noncomputable def prodModuleIntoFree :
    (∀ i, P i) →ₗ[∀ i, K i] (Fin N → ∀ i, K i) where
  toFun p j i := fiberIntoFree K P N hN i (p i) j
  map_add' p q := funext fun j => funext fun i =>
    congrFun (map_add (fiberIntoFree K P N hN i) (p i) (q i)) j
  map_smul' a p := funext fun j => funext fun i =>
    congrFun (map_smul (fiberIntoFree K P N hN i) (a i) (p i)) j

/-- A retraction from the finite free module onto the product module. -/
@[no_expose]
noncomputable def prodModuleFromFree :
    (Fin N → ∀ i, K i) →ₗ[∀ i, K i] (∀ i, P i) where
  toFun v i := fiberFromFree K P N hN i (fun j => v j i)
  map_add' v w := funext fun i =>
    map_add (fiberFromFree K P N hN i) (fun j => v j i) (fun j => w j i)
  map_smul' a v := funext fun i =>
    map_smul (fiberFromFree K P N hN i) (a i) (fun j => v j i)

/-- The chosen retraction is left inverse to the chosen injection. -/
lemma prodModuleFromFree_comp_prodModuleIntoFree :
    (prodModuleFromFree K P N hN).comp
      (prodModuleIntoFree K P N hN) = LinearMap.id := by
  ext p i
  exact LinearMap.ext_iff.mp (fiberFromFree_comp_fiberIntoFree K P N hN i) (p i)

include N hN in
/-- Products of vector spaces with uniformly bounded fiber dimension are finite
over the product ring. -/
lemma prodModule_finite_of_uniform_finrank :
    Module.Finite (∀ i, K i) (∀ i, P i) := by
  exact Module.Finite.of_surjective
    (prodModuleFromFree K P N hN)
    (fun x => ⟨prodModuleIntoFree K P N hN x,
      LinearMap.congr_fun (prodModuleFromFree_comp_prodModuleIntoFree K P N hN) x⟩)

include N hN in
/-- Products of vector spaces with uniformly bounded fiber dimension are
projective over the product ring. -/
lemma prodModule_projective_of_uniform_finrank :
    Module.Projective (∀ i, K i) (∀ i, P i) := by
  exact Module.Projective.of_split
    (prodModuleIntoFree K P N hN)
    (prodModuleFromFree K P N hN)
    (prodModuleFromFree_comp_prodModuleIntoFree K P N hN)

end UniformProduct

namespace FiniteProjectiveModule

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : ∀ i, FiniteProjectiveModule (K i))
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i).M ≤ N)

/-- A product of finite-dimensional vector spaces with uniformly bounded dimensions,
as a finite projective module over the product ring. -/
noncomputable def piOfUniformFinrank : FiniteProjectiveModule (∀ i, K i) where
  M := ∀ i, (P i).M
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := prodModule_finite_of_uniform_finrank K (fun i => (P i).M) N hN
  instProjective := prodModule_projective_of_uniform_finrank K (fun i => (P i).M) N hN

/-- Extending the uniformly bounded product along evaluation recovers that factor. -/
noncomputable def piOfUniformFinrankEvalIso (i : I) :
    (piOfUniformFinrank K P N hN).baseChange (Pi.evalRingHom K i) ≅ P i :=
  isoOfLinearEquiv _ ((evalTensorPiEquiv K (fun j => (P j).M) i (K i)).trans
    (TensorProduct.lid (K i) _))

/-- A componentwise isomorphism between uniformly bounded products.  The two
uniform bounds may be different. -/
noncomputable def piOfUniformFinrankIso
    {Q : ∀ i, FiniteProjectiveModule (K i)} {NQ : ℕ}
    {hQ : ∀ i, Module.finrank (K i) (Q i).M ≤ NQ}
    (e : ∀ i, CategoryTheory.Iso (P i) (Q i)) :
    CategoryTheory.Iso (piOfUniformFinrank K P N hN) (piOfUniformFinrank K Q NQ hQ) :=
  isoOfLinearEquiv _ <|
    (AddEquiv.piCongrRight fun i => (isoToLinearEquiv (K i) (e i)).toAddEquiv).toLinearEquiv
      fun a p => funext fun i => map_smul (isoToLinearEquiv (K i) (e i)) (a i) (p i)

@[simp]
lemma piOfUniformFinrankIso_hom_apply
    {Q : ∀ i, FiniteProjectiveModule (K i)} {NQ : ℕ}
    {hQ : ∀ i, Module.finrank (K i) (Q i).M ≤ NQ}
    (e : ∀ i, CategoryTheory.Iso (P i) (Q i))
    (p : (piOfUniformFinrank K P N hN).M) (i : I) :
    (let h : (piOfUniformFinrank K P N hN).M →ₗ[∀ i, K i]
        (piOfUniformFinrank K Q NQ hQ).M := (piOfUniformFinrankIso K P N hN e).hom;
      (h p) i) =
      (let h : (P i).M →ₗ[K i] (Q i).M := (e i).hom
       h (p i)) := rfl

@[simp]
lemma piOfUniformFinrankIso_inv_apply
    {Q : ∀ i, FiniteProjectiveModule (K i)} {NQ : ℕ}
    {hQ : ∀ i, Module.finrank (K i) (Q i).M ≤ NQ}
    (e : ∀ i, CategoryTheory.Iso (P i) (Q i))
    (q : (piOfUniformFinrank K Q NQ hQ).M) (i : I) :
    (let h : (piOfUniformFinrank K Q NQ hQ).M →ₗ[∀ i, K i]
        (piOfUniformFinrank K P N hN).M := (piOfUniformFinrankIso K P N hN e).inv;
      (h q) i) =
      (let h : (Q i).M →ₗ[K i] (P i).M := (e i).inv
       h (q i)) := rfl

/-- The chosen split injection of a single fiber into the uniform finite free
module. -/
@[no_expose]
noncomputable def fiberCoordIntoFree (i : I) :
    (P i).M →ₗ[K i] (Fin N → K i) :=
  fiberIntoFree K (fun i => (P i).M) N hN i

/-- The split injection of `piOfUniformFinrank` into a finite free module. -/
noncomputable def piUniformIntoFree :
    (piOfUniformFinrank K P N hN).M →ₗ[∀ i, K i] (Fin N → ∀ i, K i) :=
  prodModuleIntoFree K (fun i => (P i).M) N hN

@[simp]
lemma piUniformIntoFree_apply
    (p : (piOfUniformFinrank K P N hN).M) (c : Fin N) (i : I) :
    piUniformIntoFree K P N hN p c i = fiberCoordIntoFree K P N hN i (p i) c := by
  rfl

/-- The retraction from the finite free module onto `piOfUniformFinrank`. -/
noncomputable def piUniformFromFree :
    (Fin N → ∀ i, K i) →ₗ[∀ i, K i] (piOfUniformFinrank K P N hN).M :=
  prodModuleFromFree K (fun i => (P i).M) N hN

/-- The free-module retraction is left inverse to the free-module injection. -/
lemma piUniformFromFree_comp_piUniformIntoFree :
    (piUniformFromFree K P N hN).comp (piUniformIntoFree K P N hN) = LinearMap.id :=
  prodModuleFromFree_comp_prodModuleIntoFree K (fun i => (P i).M) N hN

/-- The split retraction from the uniform finite free module onto a single fiber. -/
@[no_expose]
noncomputable def fiberCoordFromFree (i : I) :
    (Fin N → K i) →ₗ[K i] (P i).M :=
  fiberFromFree K (fun i => (P i).M) N hN i

@[simp]
lemma piUniformFromFree_apply (v : Fin N → ∀ i, K i) (i : I) :
    piUniformFromFree K P N hN v i = fiberCoordFromFree K P N hN i (fun j => v j i) := by
  rfl

/-- The fiber free-module retraction is left inverse to the fiber injection. -/
lemma fiberCoordFromFree_comp_fiberCoordIntoFree (i : I) :
    (fiberCoordFromFree K P N hN i).comp (fiberCoordIntoFree K P N hN i) = LinearMap.id :=
  fiberFromFree_comp_fiberIntoFree K (fun i => (P i).M) N hN i

end FiniteProjectiveModule

end Novikov.LinearAlgebra
