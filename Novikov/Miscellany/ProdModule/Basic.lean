module

public import Novikov.Miscellany.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.CategoryTheory.Iso

/-!
# Uniformly bounded products of finite projective modules

This file constructs explicit finite-free splittings for uniformly bounded
products of finite-dimensional vector spaces and packages those products as
finite projective modules over the product ring.
-/

@[expose] public section

open LinearMap CategoryTheory

namespace Novikov.Miscellany

section UniformProduct

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : I → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module (K i) (P i)]
variable [∀ i, Module.Finite (K i) (P i)]
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i) ≤ N)

private noncomputable def fiberEquiv (i : I) : P i ≃ₗ[K i]
    (Fin (Module.finrank (K i) (P i)) → K i) :=
  (Module.finBasis (K i) (P i)).equivFun

private noncomputable def fiberExtend (i : I) :
    (Fin (Module.finrank (K i) (P i)) → K i) →ₗ[K i] (Fin N → K i) where
  toFun v j := if h : (j : ℕ) < Module.finrank (K i) (P i) then v ⟨j, h⟩ else 0
  map_add' v w := by
    ext j
    by_cases h : (j : ℕ) < Module.finrank (K i) (P i)
    · simp [h]
    · simp [h]
  map_smul' a v := by
    ext j
    by_cases h : (j : ℕ) < Module.finrank (K i) (P i)
    · simp [h]
    · simp [h]

private noncomputable def fiberTruncate (i : I) :
    (Fin N → K i) →ₗ[K i] (Fin (Module.finrank (K i) (P i)) → K i) where
  toFun v j := v ⟨j, lt_of_lt_of_le j.isLt (hN i)⟩
  map_add' v w := by
    ext j
    rfl
  map_smul' a v := by
    ext j
    rfl

private noncomputable def fiberIntoFree (i : I) : P i →ₗ[K i] (Fin N → K i) :=
  (fiberExtend K P N i).comp (fiberEquiv K P i).toLinearMap

private noncomputable def fiberFromFree (i : I) : (Fin N → K i) →ₗ[K i] P i :=
  (fiberEquiv K P i).symm.toLinearMap.comp (fiberTruncate K P N hN i)

omit [∀ i, Module.Finite (K i) (P i)] in
private lemma fiberTruncate_comp_fiberExtend (i : I) :
    (fiberTruncate K P N hN i).comp (fiberExtend K P N i) = LinearMap.id := by
  ext v j
  simp [fiberTruncate, fiberExtend, j.isLt]

private lemma fiberFromFree_comp_fiberIntoFree (i : I) :
    (fiberFromFree K P N hN i).comp (fiberIntoFree K P N i) = LinearMap.id := by
  ext p
  change (fiberEquiv K P i).symm
      ((fiberTruncate K P N hN i) ((fiberExtend K P N i) ((fiberEquiv K P i) p))) = p
  rw [← LinearMap.comp_apply, fiberTruncate_comp_fiberExtend]
  exact LinearEquiv.symm_apply_apply (fiberEquiv K P i) p

/-- The split injection from a product of uniformly bounded finite-dimensional
fibers into a finite free module over the product ring. -/
@[no_expose]
noncomputable def prodModuleIntoFree :
    (∀ i, P i) →ₗ[∀ i, K i] (Fin N → ∀ i, K i) where
  toFun p j i := fiberIntoFree K P N i (p i) j
  map_add' p q := by
    ext j i
    change (fiberIntoFree K P N i ((p + q) i)) j =
      (fiberIntoFree K P N i (p i) + fiberIntoFree K P N i (q i)) j
    rw [Pi.add_apply, map_add]
  map_smul' a p := by
    ext j i
    change (fiberIntoFree K P N i (a i • p i)) j =
      (a i • fiberIntoFree K P N i (p i)) j
    rw [map_smul]

/-- A retraction from the finite free module onto the product module. -/
@[no_expose]
noncomputable def prodModuleFromFree :
    (Fin N → ∀ i, K i) →ₗ[∀ i, K i] (∀ i, P i) where
  toFun v i := fiberFromFree K P N hN i (fun j => v j i)
  map_add' v w := by
    ext i
    change fiberFromFree K P N hN i (fun j => v j i + w j i) =
      fiberFromFree K P N hN i (fun j => v j i) +
        fiberFromFree K P N hN i (fun j => w j i)
    exact map_add (fiberFromFree K P N hN i) (fun j => v j i) (fun j => w j i)
  map_smul' a v := by
    ext i
    change fiberFromFree K P N hN i (fun j => a i • v j i) =
      a i • fiberFromFree K P N hN i (fun j => v j i)
    exact map_smul (fiberFromFree K P N hN i) (a i) (fun j => v j i)

/-- The explicit retraction is left inverse to the explicit injection. -/
lemma prodModuleFromFree_comp_prodModuleIntoFree :
    (prodModuleFromFree K P N hN).comp
      (prodModuleIntoFree K P N) = LinearMap.id := by
  ext p i
  exact LinearMap.ext_iff.mp (fiberFromFree_comp_fiberIntoFree K P N hN i) (p i)

include N hN in
/-- Products of vector spaces with uniformly bounded fiber dimension are finite
over the product ring. -/
lemma prodModule_finite_of_uniform_finrank :
    Module.Finite (∀ i, K i) (∀ i, P i) := by
  exact Module.Finite.of_surjective
    (prodModuleFromFree K P N hN)
    (fun x => ⟨prodModuleIntoFree K P N x,
      LinearMap.congr_fun (prodModuleFromFree_comp_prodModuleIntoFree K P N hN) x⟩)

include N hN in
/-- Products of vector spaces with uniformly bounded fiber dimension are
projective over the product ring. -/
lemma prodModule_projective_of_uniform_finrank :
    Module.Projective (∀ i, K i) (∀ i, P i) := by
  exact Module.Projective.of_split
    (prodModuleIntoFree K P N)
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

/-- A componentwise isomorphism between uniformly bounded products.  The two
uniform bounds may be different. -/
noncomputable def piOfUniformFinrankIso
    {Q : ∀ i, FiniteProjectiveModule (K i)} {NQ : ℕ}
    {hQ : ∀ i, Module.finrank (K i) (Q i).M ≤ NQ}
    (e : ∀ i, CategoryTheory.Iso (P i) (Q i)) :
    CategoryTheory.Iso (piOfUniformFinrank K P N hN) (piOfUniformFinrank K Q NQ hQ) where
  hom := {
    toFun := fun p i =>
      let h : (P i).M →ₗ[K i] (Q i).M := (e i).hom
      h (p i)
    map_add' := by
      intro p q
      funext i
      let h : (P i).M →ₗ[K i] (Q i).M := (e i).hom
      exact map_add h (p i) (q i)
    map_smul' := by
      intro a p
      funext i
      let h : (P i).M →ₗ[K i] (Q i).M := (e i).hom
      exact map_smul h (a i) (p i) }
  inv := {
    toFun := fun q i =>
      let h : (Q i).M →ₗ[K i] (P i).M := (e i).inv
      h (q i)
    map_add' := by
      intro p q
      funext i
      let h : (Q i).M →ₗ[K i] (P i).M := (e i).inv
      exact map_add h (p i) (q i)
    map_smul' := by
      intro a p
      funext i
      let h : (Q i).M →ₗ[K i] (P i).M := (e i).inv
      exact map_smul h (a i) (p i) }
  hom_inv_id := by
    apply LinearMap.ext
    intro p
    funext i
    let hPQ : (P i).M →ₗ[K i] (Q i).M := (e i).hom
    let hQP : (Q i).M →ₗ[K i] (P i).M := (e i).inv
    change hQP (hPQ (p i)) = p i
    have hlin : hQP.comp hPQ = LinearMap.id := by
      exact (e i).hom_inv_id
    exact LinearMap.congr_fun hlin (p i)
  inv_hom_id := by
    apply LinearMap.ext
    intro q
    funext i
    let hPQ : (P i).M →ₗ[K i] (Q i).M := (e i).hom
    let hQP : (Q i).M →ₗ[K i] (P i).M := (e i).inv
    change hPQ (hQP (q i)) = q i
    have hlin : hPQ.comp hQP = LinearMap.id := by
      exact (e i).inv_hom_id
    exact LinearMap.congr_fun hlin (q i)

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
  fiberIntoFree K (fun i => (P i).M) N i

/-- The split injection of `piOfUniformFinrank` into a finite free module. -/
noncomputable def piUniformIntoFree :
    (piOfUniformFinrank K P N hN).M →ₗ[∀ i, K i] (Fin N → ∀ i, K i) :=
  prodModuleIntoFree K (fun i => (P i).M) N

@[simp]
lemma piUniformIntoFree_apply
    (p : (piOfUniformFinrank K P N hN).M) (c : Fin N) (i : I) :
    piUniformIntoFree K P N hN p c i = fiberCoordIntoFree K P N i (p i) c := by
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
    (fiberCoordFromFree K P N hN i).comp (fiberCoordIntoFree K P N i) = LinearMap.id :=
  fiberFromFree_comp_fiberIntoFree K (fun i => (P i).M) N hN i

end FiniteProjectiveModule

end Novikov.Miscellany
