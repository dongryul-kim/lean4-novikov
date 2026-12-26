module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Coordinates of a split embedding after base change

A splitting into a finite free module gives coordinates over every algebra, without flatness.
-/

@[expose] public section

open TensorProduct

namespace Novikov.LinearAlgebra.SplitEmbedding

variable {A : Type*} [CommSemiring A] {M : Type*} [AddCommMonoid M] [Module A M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (into : M →ₗ[A] (ι → A)) (down : (ι → A) →ₗ[A] M)
variable (S : Type*) [CommSemiring S] [Algebra A S]

/-- Finite-free coordinates after extending scalars along `A → S`. -/
noncomputable def baseChangeCoord : S ⊗[A] M →ₗ[S] (ι → S) :=
  (TensorProduct.piScalarRight A S S ι).toLinearMap.comp (LinearMap.baseChange S into)

@[simp]
lemma baseChangeCoord_tmul (s : S) (m : M) :
    baseChangeCoord into S (s ⊗ₜ[A] m) = fun c => into m c • s := by
  ext c
  simp [baseChangeCoord]

/-- Apply the base-changed retraction to a finite-free coordinate vector. -/
noncomputable def baseChangeFromCoord : (ι → S) →ₗ[S] S ⊗[A] M :=
  (LinearMap.baseChange S down).comp (TensorProduct.piScalarRight A S S ι).symm.toLinearMap

/-- Extending a coordinate vector and then retracting gives the extension of its image. -/
@[simp]
lemma baseChangeFromCoord_algebraMap (v : ι → A) :
    baseChangeFromCoord down S (fun j => algebraMap A S (v j)) = 1 ⊗ₜ[A] down v := by
  have hv : (fun j => algebraMap A S (v j)) =
      TensorProduct.piScalarRight A S S ι ((1 : S) ⊗ₜ[A] v) := by
    ext j
    simp [Algebra.smul_def]
  rw [hv]
  simp only [baseChangeFromCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

/-- The splitting is preserved by base change and passage to coordinates. -/
lemma baseChangeFromCoord_leftInverse (h : down.comp into = LinearMap.id) :
    Function.LeftInverse (baseChangeFromCoord down S) (baseChangeCoord into S) := by
  intro x
  let e := TensorProduct.piScalarRight A S S ι
  change (LinearMap.baseChange S down) (e.symm (e ((LinearMap.baseChange S into) x))) = x
  rw [LinearEquiv.symm_apply_apply]
  have hS : (LinearMap.baseChange S down).comp (LinearMap.baseChange S into) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]
  exact LinearMap.congr_fun hS x

/-- Coordinates from a split embedding are injective after every base change. -/
lemma baseChangeCoord_injective (h : down.comp into = LinearMap.id) :
    Function.Injective (baseChangeCoord into S) :=
  (baseChangeFromCoord_leftInverse into down S h).injective

end Novikov.LinearAlgebra.SplitEmbedding
