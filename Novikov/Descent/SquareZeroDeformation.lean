module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (baseChangeLinearEquiv)
public import Novikov.RingTheory.ModuleLifting -- shake: keep (module lifting)
public import Novikov.Descent.Abstract.Category -- shake: keep (underlying equivalence)
public import Novikov.Descent.Normalization
public import Novikov.Descent.SquareZero
public import Novikov.Descent.Abstract.Constant -- shake: keep (constant descent)

/-!
# Square-zero deformation of Novikov descent data

This file isolates the normalization-heavy deformation argument from the
reusable additive and coefficientwise square-zero machinery. In particular,
the concrete coefficient comparison is checked once here rather than whenever
`SquareZero.lean` changes.
-/

@[expose] public section

namespace Novikov.Descent

open Novikov Novikov.LinearAlgebra TensorProduct
open Novikov.RingTheory

universe u

open CategoryTheory Abstract

/-! ## The constant normalized descent isomorphism -/

private noncomputable def realConstantπ₁Elem
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) (p : P.M) :
    π₁s (realC A)
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
  letI : Module E.R₀ P.M := P.instModule
  let e₀₁Alg : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₁ := e₀₁Alg
  let e₁₂Alg : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  letI : Algebra E.R₁ E.R₂ := e₁₂Alg
  letI : Module E.R₁ (realC A).R₂ := e₁₂Alg.toModule
  change E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M)
  exact (show E.R₂ from r) ⊗ₜ[E.R₁]
    ((1 : E.R₁) ⊗ₜ[E.R₀] p)

private noncomputable def realConstantπ₂Elem
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) (p : P.M) :
    π₂s (realC A)
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
  letI : Module E.R₀ P.M := P.instModule
  let e₀₁Alg : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₁ := e₀₁Alg
  let e₁₂Alg : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  letI : Algebra E.R₁ E.R₂ := e₁₂Alg
  letI : Module E.R₁ (realC A).R₂ := e₁₂Alg.toModule
  change E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M)
  exact (show E.R₂ from r) ⊗ₜ[E.R₁]
    ((1 : E.R₁) ⊗ₜ[E.R₀] p)

private lemma realConstantPullbackπ₁Equiv_symm_tmul
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) (p : P.M) :
    (realConstantPullbackπ₁Equiv P).symm (r ⊗ₜ[A] p) =
      realConstantπ₁Elem P r p := by
  rw [realConstantPullbackπ₁Equiv, realConstantπ₁Elem]
  let R₁ := NovikovSeries (⊤ : AddSubgroup ℝ) Unit A
  let R₂ := NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A
  let aR₁ : Algebra A R₁ :=
    (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀.toAlgebra
  let aR₂ : Algebra A R₂ := inferInstance
  let : Algebra A R₁ := aR₁
  let : SMul A R₁ := aR₁.toSMul
  let : Module A R₁ := aR₁.toModule
  let : Algebra A R₂ := aR₂
  let : SMul A R₂ := aR₂.toSMul
  let : Module A R₂ := aR₂.toModule
  let r₁R₂Alg : Algebra R₁ R₂ := (realC A).π₁.toAlgebra
  let : Algebra R₁ R₂ := r₁R₂Alg
  let : SMul R₁ R₂ := r₁R₂Alg.toSMul
  let : Module R₁ R₂ := r₁R₂Alg.toModule
  let : IsScalarTower A R₁ R₂ :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      change algebraMapNovikov a = substitute (fun _ : Unit => (0 : Fin 2))
        (algebraMapNovikov a)
      exact (substitute_algebraMap _ a).symm)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul
    A R₁ R₂ r p

private lemma realConstantPullbackπ₂Equiv_tmul
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) (p : P.M) :
    realConstantPullbackπ₂Equiv P (realConstantπ₂Elem P r p) =
      r ⊗ₜ[A] p := by
  rw [realConstantPullbackπ₂Equiv, realConstantπ₂Elem]
  let R₁ := NovikovSeries (⊤ : AddSubgroup ℝ) Unit A
  let R₂ := NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A
  let aR₁ : Algebra A R₁ :=
    (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀.toAlgebra
  let aR₂ : Algebra A R₂ := inferInstance
  let : Algebra A R₁ := aR₁
  let : SMul A R₁ := aR₁.toSMul
  let : Module A R₁ := aR₁.toModule
  let : Algebra A R₂ := aR₂
  let : SMul A R₂ := aR₂.toSMul
  let : Module A R₂ := aR₂.toModule
  let r₁R₂Alg : Algebra R₁ R₂ := (realC A).π₂.toAlgebra
  let : Algebra R₁ R₂ := r₁R₂Alg
  let : SMul R₁ R₂ := r₁R₂Alg.toSMul
  let : Module R₁ R₂ := r₁R₂Alg.toModule
  let : IsScalarTower A R₁ R₂ :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      change algebraMapNovikov a = substitute (fun _ : Unit => (1 : Fin 2))
        (algebraMapNovikov a)
      exact (substitute_algebraMap _ a).symm)
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange A R₁ R₂ R₂ P.M)
      (r ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[A] p)) = r ⊗ₜ[A] p
  simpa only [one_smul] using
    (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul
      A R₁ R₂ r p (1 : R₁))

-- Keep these definitions opaque while matching the pure-tensor wrappers.
attribute [local irreducible]
  realConstantPullbackπ₁Equiv realConstantPullbackπ₂Equiv

/-- The constant descent isomorphism normalizes to the identity. -/
lemma normalizedPhi_constant
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A) :
    normalizedPhi P
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.id_apply, hx, hy]
  | tmul r p =>
      change realConstantPullbackπ₂Equiv P
          (((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ
            ((realConstantPullbackπ₁Equiv P).symm (r ⊗ₜ[A] p))) =
        r ⊗ₜ[A] p
      rw [realConstantPullbackπ₁Equiv_symm_tmul]
      have hφ :
          ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ
              (realConstantπ₁Elem P r p) =
            realConstantπ₂Elem P r p := by
        let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
        let : Module E.R₀ P.M := P.instModule
        let : Module.Finite E.R₀ P.M := P.instFinite
        let : Module.Projective E.R₀ P.M := P.instProjective
        rw [show ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ =
          (DescentDatum.constant E P.M).φ from rfl]
        rw [realConstantπ₁Elem, realConstantπ₂Elem]
        have h := DescentDatum.constant_φ_tmul E P.M
          (show E.R₂ from r) (1 : E.R₁) p
        rw [E.π₁.map_one, one_mul] at h
        have hC : E.toCosimplicialRing = realC A := rfl
        have hK : DescentDatum.constant E P.M =
            (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P := rfl
        cases hC
        cases hK
        exact h
      rw [hφ, realConstantPullbackπ₂Equiv_tmul]

/-- The two canonical level-two tensor coordinates identify elements related by
the descent isomorphism of a constant real Novikov module. -/
lemma realConstantPullbackEquiv_commute_φ
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (z : π₁s (realC A)
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    realConstantPullbackπ₂Equiv P
        (((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ z) =
      realConstantPullbackπ₁Equiv P z := by
  have h := LinearMap.congr_fun (normalizedPhi_constant P)
    (realConstantPullbackπ₁Equiv P z)
  change realConstantPullbackπ₂Equiv P
      (((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ
        ((realConstantPullbackπ₁Equiv P).symm
          (realConstantPullbackπ₁Equiv P z))) =
    realConstantPullbackπ₁Equiv P z at h
  erw [(realConstantPullbackπ₁Equiv P).symm_apply_apply z] at h
  exact h

/-! ## The square-zero deformation argument -/

private theorem exists_lifted_constant_reduction
    (A B : Type u) [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (hM : ∃ Q : FiniteProjectiveModule.{u, u} B,
      Nonempty
        ((vectToNovikovDescent.{0, u, u}
            (⊤ : AddSubgroup ℝ) B).obj Q ≅
          M.baseChange (realCCoeffHom q))) :
    ∃ P : FiniteProjectiveModule.{u, u} A,
      Nonempty
        (M.baseChange (realCCoeffHom q) ≅
          ((vectToNovikovDescent.{0, u, u}
            (⊤ : AddSubgroup ℝ) A).obj P).baseChange
              (realCCoeffHom q)) := by
  rcases hM with ⟨Q, ⟨eBar⟩⟩
  obtain ⟨P, ⟨eQ⟩⟩ := FiniteProjectiveModule.exists_lift_of_isNilpotent_ker q hq ⟨2, hq_sq⟩ Q
  refine ⟨P, ⟨?_⟩⟩
  exact eBar.symm ≪≫
    (vectToNovikovDescent (⊤ : AddSubgroup ℝ) B).mapIso eQ.symm ≪≫
      (vectToNovikovDescentBaseChangeIso q P).symm

private theorem exists_underlying_linearEquiv_lift
    (A B : Type u) [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (P : FiniteProjectiveModule.{u, u} A)
    (eRed :
      M.baseChange (realCCoeffHom q) ≅
        ((vectToNovikovDescent.{0, u, u}
          (⊤ : AddSubgroup ℝ) A).obj P).baseChange
            (realCCoeffHom q)) :
    let C := (vectToNovikovDescent.{0, u, u}
      (⊤ : AddSubgroup ℝ) A).obj P
    let F := realCCoeffHom q
    ∃ θ : M.M ≃ₗ[(realC A).R₁] C.M,
      baseChangeLinearEquiv F.f₁ θ = Abstract.DescentDatum.isoToLinearEquiv eRed ∧
        Nonempty (M ≅ M.transport θ) := by
  let C := (vectToNovikovDescent.{0, u, u}
    (⊤ : AddSubgroup ℝ) A).obj P
  let F := realCCoeffHom q
  have hF_surj : Function.Surjective F.f₁ := by
    rw [show F.f₁ = mapRingHom q from realCCoeffHom_f₁ q]
    exact mapRingHom_surjective q hq
  have hF_sq : RingHom.ker F.f₁ ^ 2 = ⊥ := by
    rw [show F.f₁ = mapRingHom q from realCCoeffHom_f₁ q]
    exact mapRingHom_ker_sq q hq_sq
  obtain ⟨θ, hθ⟩ := exists_linearEquiv_lift_of_isNilpotent_ker
    F.f₁ hF_surj ⟨2, hF_sq⟩ (Abstract.DescentDatum.isoToLinearEquiv eRed)
  exact ⟨θ, hθ, ⟨M.transportIso θ⟩⟩

/-- Coefficient base change of a normalized descent isomorphism depends only
on coefficient base change of the descent isomorphism. -/
private theorem normalizedPhi_coefficient_eq_of_baseChangeMap_eq
    {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    (P : FiniteProjectiveModule.{u, u} A)
    (φ ψ : π₁s (realC A)
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M ≃ₗ[(realC A).R₂]
      π₂s (realC A)
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (hφ : baseChangeMap (realCCoeffHom q).f₂ φ.toLinearMap =
      baseChangeMap (realCCoeffHom q).f₂ ψ.toLinearMap) :
    q₂End q P (normalizedPhi P φ) = q₂End q P (normalizedPhi P ψ) := by
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) B
  let qR := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) q
  let : Algebra R S := qR.toAlgebra
  let : Algebra (realC A).R₂ S := qR.toAlgebra
  let : Module R (Abstract.π₁s (realC A) K.M) :=
    (inferInstance : Module (realC A).R₂ (Abstract.π₁s (realC A) K.M))
  let : Module R (Abstract.π₂s (realC A) K.M) :=
    (inferInstance : Module (realC A).R₂ (Abstract.π₂s (realC A) K.M))
  let : Module (realC A).R₂ (R ⊗[A] P.M) :=
    (inferInstance : Module R (R ⊗[A] P.M))
  have hφ' : LinearMap.baseChange S φ.toLinearMap =
      LinearMap.baseChange S ψ.toLinearMap := by
    exact hφ
  have hn : LinearMap.baseChange S (normalizedPhi P φ) =
      LinearMap.baseChange S (normalizedPhi P ψ) := by
    simp only [normalizedPhi]
    let e₁ := (realConstantPullbackπ₁Equiv P).symm.toLinearMap
    let e₂ := (realConstantPullbackπ₂Equiv P).toLinearMap
    erw [LinearMap.baseChange_comp (A := S) (φ.toLinearMap ∘ₗ e₁) e₂,
      LinearMap.baseChange_comp (A := S) (ψ.toLinearMap ∘ₗ e₁) e₂,
      LinearMap.baseChange_comp (A := S) e₁ φ.toLinearMap,
      LinearMap.baseChange_comp (A := S) e₁ ψ.toLinearMap]
    apply LinearMap.ext
    intro x
    exact congrArg
      (fun y => LinearMap.baseChange S
        (realConstantPullbackπ₂Equiv P).toLinearMap y)
      (LinearMap.congr_fun hφ'
        (LinearMap.baseChange S
          (realConstantPullbackπ₁Equiv P).symm.toLinearMap x))
  rw [q₂End, Novikov.coefficientEndBaseChange]
  exact congrArg (Novikov.coefficientModuleBaseChangeEquiv q P).conjRingEquiv hn

private theorem normalizedPhi_coefficient_eq_constant
    {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (eRed : M.baseChange (realCCoeffHom q) ≅
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).baseChange
        (realCCoeffHom q))
    (hθ : baseChangeLinearEquiv
        (A := (realC A).R₁) (B := (realC B).R₁)
        (realCCoeffHom q).f₁ θ = Abstract.DescentDatum.isoToLinearEquiv eRed) :
    q₂End q P (normalizedPhi P (M.transport θ).φ) =
      q₂End q P (normalizedPhi P
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).φ) := by
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  let F := realCCoeffHom q
  apply normalizedPhi_coefficient_eq_of_baseChangeMap_eq q P
  exact Abstract.DescentDatum.baseChangeMap_transport_φ_eq
    F M K θ eRed hθ

private theorem normalizedPhi_coefficient_eq_id
    {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (eRed : M.baseChange (realCCoeffHom q) ≅
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).baseChange
        (realCCoeffHom q))
    (hθ : baseChangeLinearEquiv
        (A := (realC A).R₁) (B := (realC B).R₁)
        (realCCoeffHom q).f₁ θ = Abstract.DescentDatum.isoToLinearEquiv eRed) :
    q₂End q P (normalizedPhi P (M.transport θ).φ) = LinearMap.id := by
  rw [normalizedPhi_coefficient_eq_constant q P M θ eRed hθ]
  rw [normalizedPhi_constant]
  exact map_one (q₂End q P)

private theorem normalizedPhi_sub_id_coefficient_eq_zero
    {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (eRed : M.baseChange (realCCoeffHom q) ≅
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).baseChange
        (realCCoeffHom q))
    (hθ : baseChangeLinearEquiv
        (A := (realC A).R₁) (B := (realC B).R₁)
        (realCCoeffHom q).f₁ θ = Abstract.DescentDatum.isoToLinearEquiv eRed) :
    q₂End q P (normalizedPhi P (M.transport θ).φ - LinearMap.id) = 0 := by
  rw [map_sub, normalizedPhi_coefficient_eq_id q P M θ eRed hθ]
  rw [show q₂End q P LinearMap.id = LinearMap.id from map_one (q₂End q P)]
  exact sub_self LinearMap.id

private theorem face_coefficient_eq_zero
    {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (f : Fin 2 → Fin 3)
    (δ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M))
    (hδq : q₂End q P δ = 0) :
    q₃End q P (normalizedEndBaseChange (substituteAlgHom f) P δ) = 0 := by
  change Novikov.coefficientEndBaseChange (ι := Fin 3) q P
    (normalizedEndBaseChange (substituteAlgHom f) P δ) = 0
  rw [normalizedEndBaseChange_coefficient_naturality]
  change normalizedEndBaseChange (substituteAlgHom f)
    (P.baseChange q) (q₂End q P δ) = 0
  rw [hδq, map_zero]

private theorem sub_id_is_add_cocycle
    {C D : Type u} [CommRing C] [CommRing D]
    (q : C →+* D) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (P : FiniteProjectiveModule C)
    (ψ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M))
    (hψ : π₂₃End P ψ ∘ₗ π₁₂End P ψ = π₁₃End P ψ)
    (hδq : q₂End q P (ψ - LinearMap.id) = 0) :
    let δ := ψ - LinearMap.id
    π₁₃End P δ = π₂₃End P δ + π₁₂End P δ := by
  let δ := ψ - LinearMap.id
  have h12q : q₃End q P (π₁₂End P δ) = 0 :=
    face_coefficient_eq_zero q P Fin.castSucc δ hδq
  have h23q : q₃End q P (π₂₃End P δ) = 0 :=
    face_coefficient_eq_zero q P Fin.succ δ hδq
  have hcomp : π₂₃End P δ ∘ₗ π₁₂End P δ = 0 :=
    Novikov.comp_eq_zero_of_coefficientEndBaseChange_eq_zero
      q hq hq_sq P (π₂₃End P δ) (π₁₂End P δ) h23q h12q
  have hψδ : ψ = LinearMap.id + δ := by
    dsimp only [δ]
    abel
  rw [hψδ, map_add, map_add, map_add] at hψ
  have h12id : π₁₂End P LinearMap.id = LinearMap.id :=
    map_one (π₁₂End P)
  have h13id : π₁₃End P LinearMap.id = LinearMap.id :=
    map_one (π₁₃End P)
  have h23id : π₂₃End P LinearMap.id = LinearMap.id :=
    map_one (π₂₃End P)
  rw [h12id, h13id, h23id] at hψ
  rw [LinearMap.add_comp] at hψ
  rw [LinearMap.comp_add, LinearMap.comp_add] at hψ
  simp only [LinearMap.id_comp, LinearMap.comp_id] at hψ
  rw [hcomp, add_zero] at hψ
  change π₁₃End P δ = π₂₃End P δ + π₁₂End P δ
  calc
    π₁₃End P δ = (LinearMap.id + π₁₃End P δ) - LinearMap.id := by abel
    _ = (LinearMap.id + π₁₂End P δ + π₂₃End P δ) - LinearMap.id :=
      congrArg (fun z => z - LinearMap.id) hψ.symm
    _ = π₂₃End P δ + π₁₂End P δ := by abel

private theorem normalizedPhi_sub_id_is_add_cocycle
    {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (eRed : M.baseChange (realCCoeffHom q) ≅
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).baseChange
        (realCCoeffHom q))
    (hθ : baseChangeLinearEquiv
        (A := (realC A).R₁) (B := (realC B).R₁)
        (realCCoeffHom q).f₁ θ = Abstract.DescentDatum.isoToLinearEquiv eRed) :
    let ψ := normalizedPhi P (M.transport θ).φ
    let δ := ψ - LinearMap.id
    π₁₃End P δ = π₂₃End P δ + π₁₂End P δ := by
  let ψ := normalizedPhi P (M.transport θ).φ
  have hψ : π₂₃End P ψ ∘ₗ π₁₂End P ψ = π₁₃End P ψ :=
    normalizedPhi_cocycle P (M.transport θ).φ (M.transport θ).cocycle
  have hδq : q₂End q P (ψ - LinearMap.id) = 0 :=
    normalizedPhi_sub_id_coefficient_eq_zero q P M θ eRed hθ
  exact sub_id_is_add_cocycle q hq hq_sq P ψ hψ hδq

private theorem exists_normalizedPhi_correcting_end
    {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (eRed : M.baseChange (realCCoeffHom q) ≅
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).baseChange
        (realCCoeffHom q))
    (hθ : baseChangeLinearEquiv
        (A := (realC A).R₁) (B := (realC B).R₁)
        (realCCoeffHom q).f₁ θ = Abstract.DescentDatum.isoToLinearEquiv eRed) :
    ∃ η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M),
      normalizedPhi P (M.transport θ).φ - LinearMap.id =
          π₁End P η - π₂End P η ∧
        q₁End q P η = 0 := by
  let ψ := normalizedPhi P (M.transport θ).φ
  let δ := ψ - LinearMap.id
  have hδ : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ :=
    normalizedPhi_sub_id_is_add_cocycle q hq hq_sq P M θ eRed hθ
  have hδq : q₂End q P δ = 0 :=
    normalizedPhi_sub_id_coefficient_eq_zero q P M θ eRed hθ
  exact exists_end_eq_sub_of_is_add_cocycle_of_map_eq_zero q P δ hδ hδq

private theorem correcting_end_sq_zero
    {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (P : FiniteProjectiveModule A)
    (η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hηq : q₁End q P η = 0) :
    η ∘ₗ η = 0 := by
  change Novikov.coefficientEndBaseChange (ι := Unit) q P η = 0 at hηq
  exact Novikov.comp_eq_zero_of_coefficientEndBaseChange_eq_zero
    q hq hq_sq P η η hηq hηq

private theorem correcting_faces_comp_eq_zero
    {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (P : FiniteProjectiveModule A)
    (η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hηq : q₁End q P η = 0) :
    π₂End P η ∘ₗ π₁End P η = 0 := by
  change Novikov.coefficientEndBaseChange (ι := Unit) q P η = 0 at hηq
  have h1 : Novikov.coefficientEndBaseChange (ι := Fin 2) q P
      (normalizedEndBaseChange
        (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) P η) = 0 :=
    normalizedEndBaseChange_coefficient_eq_zero
      q P (fun _ : Unit => (0 : Fin 2)) η hηq
  have h2 : Novikov.coefficientEndBaseChange (ι := Fin 2) q P
      (normalizedEndBaseChange
        (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) P η) = 0 :=
    normalizedEndBaseChange_coefficient_eq_zero
      q P (fun _ : Unit => (1 : Fin 2)) η hηq
  change normalizedEndBaseChange
      (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) P η ∘ₗ
    normalizedEndBaseChange
      (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) P η = 0
  exact Novikov.comp_eq_zero_of_coefficientEndBaseChange_eq_zero
    q hq hq_sq P _ _ h2 h1

private noncomputable def correctingLinearEquiv
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hη : η ∘ₗ η = 0) :
    (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M) ≃ₗ[
      NovikovSeries (⊤ : AddSubgroup ℝ) Unit A]
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M) := by
  apply LinearEquiv.ofLinearMap (LinearMap.id + η) (LinearMap.id - η)
  · rw [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_sub]
    simp only [LinearMap.id_comp, LinearMap.comp_id, hη]
    abel
  · rw [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_add]
    simp only [LinearMap.id_comp, LinearMap.comp_id, hη]
    abel

private theorem correctingLinearEquiv_toLinearMap
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hη : η ∘ₗ η = 0) :
    (correctingLinearEquiv P η hη).toLinearMap = LinearMap.id + η := rfl

private theorem correctingLinearEquiv_symm_toLinearMap
    {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hη : η ∘ₗ η = 0) :
    (correctingLinearEquiv P η hη).symm.toLinearMap = LinearMap.id - η := rfl

private theorem normalized_gauge_identity
    {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule A)
    (ψ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A ⊗[A] P.M))
    (η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hδ : ψ - LinearMap.id = π₁End P η - π₂End P η)
    (hcomp : π₂End P η ∘ₗ π₁End P η = 0) :
    ψ = π₂End P (LinearMap.id - η) ∘ₗ
      π₁End P (LinearMap.id + η) := by
  rw [map_sub, map_add]
  rw [show π₁End P LinearMap.id = LinearMap.id from map_one (π₁End P)]
  rw [show π₂End P LinearMap.id = LinearMap.id from map_one (π₂End P)]
  rw [LinearMap.sub_comp]
  rw [LinearMap.comp_add, LinearMap.comp_add]
  simp only [LinearMap.id_comp, LinearMap.comp_id]
  rw [hcomp, add_zero]
  calc
    ψ = LinearMap.id + (ψ - LinearMap.id) := by abel
    _ = LinearMap.id + (π₁End P η - π₂End P η) := by rw [hδ]
    _ = LinearMap.id + π₁End P η - π₂End P η := by abel

private theorem normalized_gauge_morphism_identity
    {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule A)
    (ψ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A ⊗[A] P.M))
    (ξ : (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M) ≃ₗ[NovikovSeries
      (⊤ : AddSubgroup ℝ) Unit A]
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hψ : ψ = π₂End P ξ.symm.toLinearMap ∘ₗ
      π₁End P ξ.toLinearMap) :
    π₁End P ξ.toLinearMap =
      π₂End P ξ.toLinearMap ∘ₗ ψ := by
  have hcancel :
      π₂End P ξ.toLinearMap ∘ₗ π₂End P ξ.symm.toLinearMap =
        LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, Module.End.mul_eq_comp,
      ξ.comp_symm]
    exact map_one (π₂End P)
  rw [hψ, ← LinearMap.comp_assoc, hcancel, LinearMap.id_comp]

/-- A normalized gauge identity transports commutation across coordinate
equivalences. -/
private theorem linearMap_commute_of_normalized_gauge
    {R X₁ X₂ Y : Type*} [CommRing R]
    [AddCommMonoid X₁] [Module R X₁]
    [AddCommMonoid X₂] [Module R X₂]
    [AddCommMonoid Y] [Module R Y]
    (a1 : X₁ ≃ₗ[R] Y) (a2 : X₂ ≃ₗ[R] Y)
    (φK φ : X₁ ≃ₗ[R] X₂)
    (p1 : X₁ ≃ₗ[R] X₁) (p2 : X₂ ≃ₗ[R] X₂)
    (ψ f1 f2 : Module.End R Y)
    (hψ : ψ = a2.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ a1.symm.toLinearMap)
    (hnorm : f1 = f2 ∘ₗ ψ)
    (h1 : f1 = a1.toLinearMap ∘ₗ p1.toLinearMap ∘ₗ a1.symm.toLinearMap)
    (h2 : f2 = a2.toLinearMap ∘ₗ p2.toLinearMap ∘ₗ a2.symm.toLinearMap)
    (hK : a2.toLinearMap ∘ₗ φK.toLinearMap ∘ₗ a1.symm.toLinearMap =
      LinearMap.id) :
    φK.toLinearMap ∘ₗ p1.toLinearMap =
      p2.toLinearMap ∘ₗ φ.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply a2.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hKx : a2 (φK (p1 x)) = a1 (p1 x) := by
    have hx := LinearMap.congr_fun hK (a1 (p1 x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.id_apply] at hx
    calc
      a2 (φK (p1 x)) = a2 (φK (a1.symm (a1 (p1 x)))) := by
        rw [a1.symm_apply_apply]
      _ = a1 (p1 x) := hx
  have h1x : f1 (a1 x) = a1 (p1 x) := by
    have hx := LinearMap.congr_fun h1 (a1 x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    calc
      f1 (a1 x) = a1 (p1 (a1.symm (a1 x))) := hx
      _ = a1 (p1 x) := by rw [a1.symm_apply_apply]
  have hψx : ψ (a1 x) = a2 (φ x) := by
    have hx := LinearMap.congr_fun hψ (a1 x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    calc
      ψ (a1 x) = a2 (φ (a1.symm (a1 x))) := hx
      _ = a2 (φ x) := by rw [a1.symm_apply_apply]
  have h2x : f2 (a2 (φ x)) = a2 (p2 (φ x)) := by
    have hx := LinearMap.congr_fun h2 (a2 (φ x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    calc
      f2 (a2 (φ x)) = a2 (p2 (a2.symm (a2 (φ x)))) := hx
      _ = a2 (p2 (φ x)) := by rw [a2.symm_apply_apply]
  calc
    a2 (φK (p1 x)) = a1 (p1 x) := hKx
    _ = f1 (a1 x) := h1x.symm
    _ = f2 (ψ (a1 x)) := by exact LinearMap.congr_fun hnorm (a1 x)
    _ = f2 (a2 (φ x)) := by rw [hψx]
    _ = a2 (p2 (φ x)) := h2x

private noncomputable def correctingDescentHom
    {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (ξ : (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M) ≃ₗ[NovikovSeries
      (⊤ : AddSubgroup ℝ) Unit A]
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hψ : normalizedPhi P (M.transport θ).φ =
      π₂End P ξ.symm.toLinearMap ∘ₗ π₁End P ξ.toLinearMap) :
    M.transport θ ⟶
      (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) Unit A
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  let kAdd : AddCommGroup K.M := K.instAddCommGroup
  let kMod : Module R K.M := K.instModule
  letI : AddCommGroup K.M := kAdd
  letI : Module R K.M := kMod
  let b := realConstantModuleEquiv P
  let ξK := b.trans (ξ.trans b.symm)
  let a1 := realConstantPullbackπ₁Equiv P
  let a2 := realConstantPullbackπ₂Equiv P
  let p1 := baseChangeLinearEquiv (realC A).π₁ ξK
  let p2 := baseChangeLinearEquiv (realC A).π₂ ξK
  let ψ := normalizedPhi P (M.transport θ).φ
  have hnorm : π₁End P ξ.toLinearMap =
      π₂End P ξ.toLinearMap ∘ₗ ψ :=
    normalized_gauge_morphism_identity P ψ ξ hψ
  have h1 := π₁End_eq_conj P ξ
  change π₁End P ξ.toLinearMap =
    a1.toLinearMap ∘ₗ p1.toLinearMap ∘ₗ a1.symm.toLinearMap at h1
  have h2 := π₂End_eq_conj P ξ
  change π₂End P ξ.toLinearMap =
    a2.toLinearMap ∘ₗ p2.toLinearMap ∘ₗ a2.symm.toLinearMap at h2
  have hK := normalizedPhi_constant P
  change a2.toLinearMap ∘ₗ K.φ.toLinearMap ∘ₗ a1.symm.toLinearMap =
    LinearMap.id at hK
  have hψ' : ψ = a2.toLinearMap ∘ₗ (M.transport θ).φ.toLinearMap ∘ₗ
      a1.symm.toLinearMap := rfl
  refine
    { toLinearMap := ξK.toLinearMap
      commute_φ := ?_ }
  change K.φ.toLinearMap ∘ₗ p1.toLinearMap =
    p2.toLinearMap ∘ₗ (M.transport θ).φ.toLinearMap
  exact linearMap_commute_of_normalized_gauge
    a1 a2 K.φ (M.transport θ).φ p1 p2 ψ
    (π₁End P ξ.toLinearMap) (π₂End P ξ.toLinearMap)
    hψ' hnorm h1 h2 hK

private noncomputable def correctingDescentIso
    {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (θ : M.M ≃ₗ[(realC A).R₁]
      ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (ξ : (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M) ≃ₗ[NovikovSeries
      (⊤ : AddSubgroup ℝ) Unit A]
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit A ⊗[A] P.M))
    (hψ : normalizedPhi P (M.transport θ).φ =
      π₂End P ξ.symm.toLinearMap ∘ₗ π₁End P ξ.toLinearMap) :
    M.transport θ ≅
      (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) Unit A
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  let kAdd : AddCommGroup K.M := K.instAddCommGroup
  let kMod : Module R K.M := K.instModule
  letI : AddCommGroup K.M := kAdd
  letI : Module R K.M := kMod
  let b := realConstantModuleEquiv P
  let ξK := b.trans (ξ.trans b.symm)
  let f := correctingDescentHom P M θ ξ hψ
  exact Abstract.DescentDatum.isoOfLinearEquiv ξK f.commute_φ

attribute [local irreducible]
  correctingLinearEquiv
  correctingDescentIso

/-- Real Novikov descent data that become constant after a surjective
square-zero coefficient map are already constant. -/
theorem novikovDescent_squareZero_of_surjective
    (A B : Type u) [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (hM : ∃ Q : FiniteProjectiveModule.{u, u} B,
      Nonempty
        ((vectToNovikovDescent.{0, u, u}
            (⊤ : AddSubgroup ℝ) B).obj Q ≅
          M.baseChange (realCCoeffHom q))) :
    ∃ P : FiniteProjectiveModule.{u, u} A,
      Nonempty
        (((vectToNovikovDescent.{0, u, u}
            (⊤ : AddSubgroup ℝ) A).obj P) ≅ M) := by
  obtain ⟨P, ⟨eRed⟩⟩ :=
    exists_lifted_constant_reduction A B q hq hq_sq M hM
  obtain ⟨θ, hθ, ⟨θIso⟩⟩ :=
    exists_underlying_linearEquiv_lift A B q hq hq_sq M P eRed
  obtain ⟨η, hδ, hηq⟩ :=
    exists_normalizedPhi_correcting_end
      q hq hq_sq P M θ eRed hθ
  have hη : η ∘ₗ η = 0 :=
    correcting_end_sq_zero q hq hq_sq P η hηq
  let ξ := correctingLinearEquiv P η hη
  have hcomp : π₂End P η ∘ₗ π₁End P η = 0 :=
    correcting_faces_comp_eq_zero q hq hq_sq P η hηq
  have hψ0 := normalized_gauge_identity P
    (normalizedPhi P (M.transport θ).φ) η hδ hcomp
  have hψ : normalizedPhi P (M.transport θ).φ =
      π₂End P ξ.symm.toLinearMap ∘ₗ π₁End P ξ.toLinearMap := by
    simpa only [ξ, correctingLinearEquiv_toLinearMap,
      correctingLinearEquiv_symm_toLinearMap] using hψ0
  let ξIso := correctingDescentIso P M θ ξ hψ
  exact ⟨P, ⟨(θIso ≪≫ ξIso).symm⟩⟩

/-- Real Novikov descent data that become constant modulo a square-zero ideal
are already constant. -/
theorem novikovDescent_squareZero
    (A : Type u) [CommRing A]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (hM : ∃ Q : FiniteProjectiveModule.{u, u} (A ⧸ I),
      Nonempty
        ((vectToNovikovDescent.{0, u, u}
            (⊤ : AddSubgroup ℝ) (A ⧸ I)).obj Q ≅
          M.baseChange
            (realCCoeffHom (Ideal.Quotient.mk I)))) :
    ∃ P : FiniteProjectiveModule.{u, u} A,
      Nonempty
        (((vectToNovikovDescent.{0, u, u}
            (⊤ : AddSubgroup ℝ) A).obj P) ≅ M) := by
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hq_sq : RingHom.ker q ^ 2 = ⊥ := by
    simpa only [q, Ideal.mk_ker] using hI
  exact novikovDescent_squareZero_of_surjective A (A ⧸ I)
    q hq hq_sq M hM

end Novikov.Descent
