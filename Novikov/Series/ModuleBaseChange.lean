module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
public import Novikov.RingTheory.SquareZero
import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Module
public import Novikov.Series.SquareZero
public import Novikov.Series.Substitute
public import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Ring

/-!
# Compatibility of Novikov module base change

This file compares the canonical Novikov module base-change equivalence with
substitution of variables and change of coefficient rings. It also packages
the corresponding comparison maps for finite-projective endomorphism modules.
-/

@[expose] public section

namespace Novikov

open Novikov.LinearAlgebra TensorProduct
open Novikov.RingTheory

/-- The Novikov module base-change equivalence intertwines extension of the
ring factor with substitution of variables. -/
theorem novikovModule_base_change_equiv_substitute
    {T : Type*} [SetLike T ℝ] [AddSubmonoidClass T ℝ] {Γ : T}
    {ι ι' C M : Type*} [Fintype ι] [Fintype ι'] [CommRing C]
    [AddCommGroup M] [Module C M] [Module.FinitePresentation C M]
    (φ : ι → ι') (x : NovikovSeries Γ ι C ⊗[C] M) :
    novikovModuleBaseChangeEquiv (Γ := Γ) (ι := ι')
        (algebraTensorMap (substituteAlgHom φ) M x) =
      substitute φ (novikovModuleBaseChangeEquiv (Γ := Γ) (ι := ι) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
      exact (substitute_add φ _ _).symm
  | tmul r m =>
      simp only [algebraTensorMap_tmul]
      change novikovBaseChangeMap Γ (substitute φ r ⊗ₜ[C] m) =
        substitute φ (novikovBaseChangeMap Γ (r ⊗ₜ[C] m))
      rw [novikovBaseChangeMap_tmul, novikovBaseChangeMap_tmul]
      rw [novikov_smul_monomial_eq_map,
        novikov_smul_monomial_eq_map]
      exact map_substitute _ φ r

/-- The canonical comparison between the two iterated tensor presentations
arising from coefficient base change. -/
noncomputable def coefficientModuleBaseChangeEquiv
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
    letI : Algebra R S :=
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
    S ⊗[R] (R ⊗[C] P.M) ≃ₗ[S] S ⊗[D] (P.baseChange q).M := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
  let qR := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q
  let cRAlg : Algebra C R := inferInstance
  let dSAlg : Algebra D S := inferInstance
  letI : Algebra C D := q.toAlgebra
  letI : Algebra C R := cRAlg
  letI : SMul C R := cRAlg.toSMul
  letI : Module C R := cRAlg.toModule
  letI : Algebra D S := dSAlg
  letI : SMul D S := dSAlg.toSMul
  letI : Module D S := dSAlg.toModule
  let rSAlg : Algebra R S := qR.toAlgebra
  letI : Algebra R S := rSAlg
  letI : SMul R S := rSAlg.toSMul
  letI : Module R S := rSAlg.toModule
  let cSAlg : Algebra C S := ((algebraMap D S).comp q).toAlgebra
  letI : Algebra C S := cSAlg
  letI : SMul C S := cSAlg.toSMul
  letI : Module C S := cSAlg.toModule
  letI : IsScalarTower C D S :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower C R S :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change (algebraMap D S) (q c) = qR ((algebraMap C R) c)
      exact (RingHom.congr_fun (Novikov.mapRingHom_comp_algebraMapNovikov q) c).symm)
  let eL : S ⊗[R] (R ⊗[C] P.M) ≃ₗ[S] S ⊗[C] P.M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange C R S S P.M
  let eR : S ⊗[D] (D ⊗[C] P.M) ≃ₗ[S] S ⊗[C] P.M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange C D S S P.M
  exact eL.trans eR.symm

private noncomputable def novikovMapSemilinear
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι C →ₛₗ[q]
      NovikovSeries (⊤ : AddSubgroup ℝ) ι D where
  toFun := mapRingHom q
  map_add' x y := by
    ext d
    simp only [mapRingHom_apply, map_add, NovikovSeries.coeff_add]
  map_smul' c x := by
    ext d
    simp only [mapRingHom_apply]
    change q (c * x.coeff d) = q c * q (x.coeff d)
    exact map_mul q c (x.coeff d)

/-- Base change of coefficient-linear endomorphisms as a semilinear map. -/
noncomputable def endBaseChangeSemilinear
    {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    Module.End C P.M →ₛₗ[q] Module.End D (P.baseChange q).M := by
  letI : Algebra C D := q.toAlgebra
  exact
    { toFun := fun u => LinearMap.baseChange D u
      map_add' := LinearMap.baseChange_add
      map_smul' := fun c u => by
        rw [LinearMap.baseChange_smul]
        apply LinearMap.ext
        intro z
        change q c • LinearMap.baseChange D u z =
          q c • LinearMap.baseChange D u z
        rfl }

/-- Apply coefficient base change simultaneously to a Novikov-series factor and
an endomorphism factor. -/
@[no_expose]
noncomputable def coefficientTensorMap
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    (NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) →ₛₗ[q]
      (NovikovSeries (⊤ : AddSubgroup ℝ) ι D ⊗[D]
        Module.End D (P.baseChange q).M) :=
  TensorProduct.map (novikovMapSemilinear q)
    (endBaseChangeSemilinear q P)

@[simp]
lemma coefficientTensorMap_tmul
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) ι C) (u : Module.End C P.M) :
    coefficientTensorMap q P (r ⊗ₜ[C] u) =
      mapRingHom q r ⊗ₜ[D] endBaseChangeSemilinear q P u := by
  simp [coefficientTensorMap, novikovMapSemilinear,
    endBaseChangeSemilinear]

/-- Coefficient base change for normalized endomorphisms, expressed in the
coefficient-normalized tensor presentation. -/
noncomputable def coefficientEndBaseChange
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
    letI : Algebra R S :=
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
    Module.End R (R ⊗[C] P.M) →+*
      Module.End S (S ⊗[D] (P.baseChange q).M) := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
  let qR := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q
  letI : Algebra R S := qR.toAlgebra
  let e : S ⊗[R] (R ⊗[C] P.M) ≃ₗ[S] S ⊗[D] (P.baseChange q).M :=
    coefficientModuleBaseChangeEquiv q P
  exact e.conjRingEquiv.toRingHom.comp
    (Module.End.baseChangeHom R S (R ⊗[C] P.M)).toRingHom

universe u

/-- Under a square-zero coefficient extension, normalized endomorphisms that
vanish after coefficient base change have zero composite. -/
theorem comp_eq_zero_of_coefficientEndBaseChange_eq_zero
    {C D : Type u} {ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (hq : Function.Surjective q)
    (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (P : FiniteProjectiveModule C)
    (u v : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) ι C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] P.M))
    (hu : coefficientEndBaseChange (ι := ι) q P u = 0)
    (hv : coefficientEndBaseChange (ι := ι) q P v = 0) :
    u ∘ₗ v = 0 := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
  let qR := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q
  let : Algebra R S := qR.toAlgebra
  let e := coefficientModuleBaseChangeEquiv (ι := ι) q P
  have hqR_surj : Function.Surjective qR :=
    mapRingHom_surjective q hq
  have hqR_sq : RingHom.ker qR ^ 2 = ⊥ :=
    mapRingHom_ker_sq q hq_sq
  change e.conjRingEquiv (LinearMap.baseChange S u) = 0 at hu
  change e.conjRingEquiv (LinearMap.baseChange S v) = 0 at hv
  exact comp_eq_zero_of_conj_baseChange_eq_zero
    qR hqR_surj hqR_sq e u v hu hv

private noncomputable def coefficientSourceElem
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) ι C) (p : P.M) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
    letI : Algebra R S :=
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
    S ⊗[R] (R ⊗[C] P.M) := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
  letI : Algebra R S :=
    (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
  exact s ⊗ₜ[R] (r ⊗ₜ[C] p)

private noncomputable def baseChangeElem
    {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C) (d : D) (p : P.M) :
    (P.baseChange q).M := by
  letI : Algebra C D := q.toAlgebra
  exact d ⊗ₜ[C] p

@[simp]
private lemma endBaseChangeSemilinear_baseChangeElem
    {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (u : Module.End C P.M) (d : D) (p : P.M) :
    endBaseChangeSemilinear q P u (baseChangeElem q P d p) =
      baseChangeElem q P d (u p) := by
  dsimp [endBaseChangeSemilinear, baseChangeElem]
  rfl

private noncomputable def coefficientTargetElem
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D) (d : D) (p : P.M) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι D ⊗[D] (P.baseChange q).M := by
  exact s ⊗ₜ[D] baseChangeElem q P d p

private lemma coefficientModuleBaseChangeEquiv_sourceElem
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) ι C) (p : P.M) :
    coefficientModuleBaseChangeEquiv q P
        (coefficientSourceElem q P s r p) =
      coefficientTargetElem q P (mapRingHom q r * s) 1 p := by
  let : Algebra C D := q.toAlgebra
  dsimp [coefficientModuleBaseChangeEquiv, coefficientSourceElem,
    coefficientTargetElem]
  change ((mapRingHom q) r * s) ⊗ₜ[D] ((1 : D) ⊗ₜ[C] p) =
    ((mapRingHom q) r * s) ⊗ₜ[D] ((1 : D) ⊗ₜ[C] p)
  rfl

private lemma coefficientTargetElem_normalize
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D) (d : D) (p : P.M) :
    coefficientTargetElem q P s d p =
      coefficientTargetElem q P ((algebraMap D _ d) * s) 1 p := by
  let : Algebra C D := q.toAlgebra
  dsimp [coefficientTargetElem]
  have hinner : d ⊗ₜ[C] p = d • ((1 : D) ⊗ₜ[C] p) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  calc
    s ⊗ₜ[D] (d ⊗ₜ[C] p) =
        s ⊗ₜ[D] (d • ((1 : D) ⊗ₜ[C] p)) :=
      congrArg (fun z : D ⊗[C] P.M => s ⊗ₜ[D] z) hinner
    _ = (d • s) ⊗ₜ[D] ((1 : D) ⊗ₜ[C] p) :=
      TensorProduct.tmul_smul d s ((1 : D) ⊗ₜ[C] p)
    _ = ((algebraMap D _ d) * s) ⊗ₜ[D] ((1 : D) ⊗ₜ[C] p) := by
      rw [Algebra.smul_def]

private lemma coefficientModuleBaseChangeEquiv_symm_targetElem
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D) (d : D) (p : P.M) :
    (coefficientModuleBaseChangeEquiv q P).symm
        (coefficientTargetElem q P s d p) =
      coefficientSourceElem q P ((algebraMap D _ d) * s) 1 p := by
  let : Algebra C D := q.toAlgebra
  apply (coefficientModuleBaseChangeEquiv q P).injective
  rw [LinearEquiv.apply_symm_apply]
  rw [coefficientModuleBaseChangeEquiv_sourceElem]
  simp only [map_one, one_mul]
  exact coefficientTargetElem_normalize q P s d p

private lemma coefficientSourceElem_baseChange_apply
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
    (r a : NovikovSeries (⊤ : AddSubgroup ℝ) ι C)
    (u : Module.End C P.M) (p : P.M) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
    letI : Algebra R S :=
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
    LinearMap.baseChange S (r • LinearMap.baseChange R u)
        (coefficientSourceElem q P s a p) =
      coefficientSourceElem q P s (r * a) (u p) := by
  dsimp [coefficientSourceElem]
  simp only [TensorProduct.smul_tmul', Algebra.smul_def,
    RingHom.algebraMap_toAlgebra, RingHom.id_apply]

private lemma coefficientTargetElem_baseChange_apply
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (c s : NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
    (d : D) (u : Module.End C P.M) (p : P.M) :
    (c • LinearMap.baseChange (NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
        (endBaseChangeSemilinear q P u))
        (coefficientTargetElem q P s d p) =
      coefficientTargetElem q P (c * s) d (u p) := by
  dsimp [coefficientTargetElem]
  simp only [endBaseChangeSemilinear_baseChangeElem,
    TensorProduct.smul_tmul', Algebra.smul_def,
    RingHom.algebraMap_toAlgebra, RingHom.id_apply]

/-- The tensor-Hom base-change equivalence commutes with coefficient base
change. -/
theorem homBaseChangeEquiv_coefficient_naturality
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) :
    homBaseChangeEquiv (R := D) (M := (P.baseChange q).M)
        (N := (P.baseChange q).M)
        (NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
        (coefficientTensorMap q P x) =
      coefficientEndBaseChange (ι := ι) q P
        (homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
          (NovikovSeries (⊤ : AddSubgroup ℝ) ι C) x) := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
  let qR := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q
  let : Algebra C D := q.toAlgebra
  let : Algebra R S := qR.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r u =>
      simp only [coefficientTensorMap_tmul, homBaseChangeEquiv_tmul]
      rw [coefficientEndBaseChange]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
      ext z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          calc
            _ = _ + _ := map_add _ z₁ z₂
            _ = _ + _ := congrArg₂ (· + ·) hz₁ hz₂
            _ = _ := (map_add _ z₁ z₂).symm
      | tmul d p =>
          change (qR r • LinearMap.baseChange S
                (endBaseChangeSemilinear q P u))
              (coefficientTargetElem q P 1 d p) =
            ((coefficientModuleBaseChangeEquiv q P).conjRingEquiv
              (LinearMap.baseChange S (r • LinearMap.baseChange R u)))
                (coefficientTargetElem q P 1 d p)
          rw [coefficientTargetElem_baseChange_apply]
          rw [LinearEquiv.conjRingEquiv_apply_apply]
          rw [coefficientModuleBaseChangeEquiv_symm_targetElem]
          rw [coefficientSourceElem_baseChange_apply]
          rw [coefficientModuleBaseChangeEquiv_sourceElem]
          rw [coefficientTargetElem_normalize]
          simp only [mul_one]
          congr 1
          ring

/-- The Novikov module base-change equivalence commutes with coefficient base
change on endomorphism coefficients. -/
theorem novikovModule_base_change_equiv_coefficient_naturality
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) :
    letI : Module.FinitePresentation C (Module.End C P.M) :=
      Module.finitePresentation_of_projective C (Module.End C P.M)
    letI : Module.FinitePresentation D (Module.End D (P.baseChange q).M) :=
      Module.finitePresentation_of_projective D (Module.End D (P.baseChange q).M)
    novikovModuleBaseChangeEquiv
        (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) (A := D)
        (M := Module.End D (P.baseChange q).M)
        (coefficientTensorMap q P x) =
      Novikov.map (endBaseChangeSemilinear q P).toAddMonoidHom
        (novikovModuleBaseChangeEquiv
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) (A := C)
          (M := Module.End C P.M) x) := by
  let E := Module.End C P.M
  let F := Module.End D (P.baseChange q).M
  let : Module.FinitePresentation C E :=
    Module.finitePresentation_of_projective C E
  let : Module.FinitePresentation D F :=
    Module.finitePresentation_of_projective D F
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r u =>
      simp only [coefficientTensorMap_tmul]
      change novikovBaseChangeMap (⊤ : AddSubgroup ℝ)
          (mapRingHom q r ⊗ₜ[D] endBaseChangeSemilinear q P u) =
        Novikov.map (endBaseChangeSemilinear q P).toAddMonoidHom
          (novikovBaseChangeMap (⊤ : AddSubgroup ℝ) (r ⊗ₜ[C] u))
      rw [novikovBaseChangeMap_tmul, novikovBaseChangeMap_tmul]
      rw [novikov_smul_monomial_eq_map,
        novikov_smul_monomial_eq_map]
      ext d p
      simp only [Novikov.map_apply, mapRingHom_apply]
      exact congrArg (fun v : Module.End D (P.baseChange q).M => v p)
        ((endBaseChangeSemilinear q P).map_smul' (r.coeff d) u).symm

/-- Coefficient base change of tensor representatives commutes with substitution
of variables. -/
theorem coefficientTensorMap_algebraTensorMap
    {C D ι κ : Type*} [CommRing C] [CommRing D] [Fintype ι] [Fintype κ]
    (q : C →+* D) (P : FiniteProjectiveModule C) (f : ι → κ)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) :
    coefficientTensorMap q P
        (algebraTensorMap (substituteAlgHom f) (Module.End C P.M) x) =
      algebraTensorMap (substituteAlgHom f)
        (Module.End D (P.baseChange q).M) (coefficientTensorMap q P x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r u =>
      simp only [algebraTensorMap_tmul, coefficientTensorMap_tmul]
      change mapRingHom q (substitute f r) ⊗ₜ[D] _ =
        substitute f (mapRingHom q r) ⊗ₜ[D] _
      rw [mapRingHom_substitute]


end Novikov
