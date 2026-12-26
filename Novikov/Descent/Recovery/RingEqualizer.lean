module

public import Novikov.Descent.Isocrystal.PullbackFrobenius
public import Novikov.LinearAlgebra.ModuleEqualizer -- shake: keep (direct API dependency)
public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
import Novikov.Series.Frobenius.Coordinate -- shake: keep (vanishing away from fixed coordinates)
public import Novikov.Series.Restrict -- shake: keep (direct API dependency)

/-!
# Frobenius equalizers on the coefficient rings of the recovery diagram
-/

@[expose] public section

open TensorProduct
open Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

section RingFrobeniusEqualizer

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- The `R₁`-algebra structure on `R₂` via `π₁`, whose image is fixed by `F2`. -/
noncomputable local instance instAlgebraRealCπ₁ : Algebra (realC A).R₁ (realC A).R₂ :=
  (realC A).π₁.toAlgebra

/-- Ring-level fixed-point equalizer: a Frobenius-fixed element of `R₂` lies in
the image of `π₁`.  This is the equalizer of `id` and `F2` for the
`R₁`-algebra `R₂` (via `π₁`), and the heart of the top-row equalizer in
Lemma 4.1. The proof mirrors `frobenius_fixed_points`: a nonzero
coefficient at an exponent with nonzero second coordinate generates an infinite
orbit under dividing by `Λ`, contradicting Novikov finiteness. -/
lemma novikovCosimplicialRing_frobenius_equalizer_π₁ (x : (realC A).R₂)
    (h : F2 (Λ := Λ) A x = x) :
    ∃ y : (realC A).R₁, x = (realC A).π₁ y := by
  -- The fixed-point relation, written on coefficients.
  have hrel : ∀ d : Fin 2 → ↥(⊤ : AddSubgroup ℝ),
      x.coeff (scaleCoordinate (Λ := Λ) (1 : Fin 2) d) = x.coeff d := by
    intro d
    have hd := congrFun (congrArg NovikovSeries.coeff h) d
    change x.coeff (scaleCoordinate (Λ := Λ) (1 : Fin 2) d) = x.coeff d at hd
    exact hd
  -- Coefficients vanish off the equalizer (`d 1 ≠ 0`), by the orbit argument.
  have hvanish : ∀ d : Fin 2 → ↥(⊤ : AddSubgroup ℝ), d 1 ≠ 0 → x.coeff d = 0 :=
    fun d hd1 => coordinateFrobenius_fixed_vanish (1 : Fin 2) x.isNovikovSeries hrel hd1
  refine ⟨Novikov.restrictFirstAxis x, ?_⟩
  apply NovikovSeries.ext
  intro d
  refine Eq.trans ?_
    (novikovCosimplicialRing_π₁_apply (⊤ : AddSubgroup ℝ) (Novikov.restrictFirstAxis x) d).symm
  by_cases hd1 : d 1 = 0
  · rw [ite_eq_left hd1]
    refine Eq.trans ?_ (Novikov.restrictFirstAxis_apply x (fun _ => d 0)).symm
    have he : (fun i : Fin 2 => if i = 0 then d 0 else 0) = d := by
      funext i
      fin_cases i
      · simp
      · simp [hd1]
    rw [he]
  · exact (hvanish d hd1).trans (ite_eq_right hd1).symm

/-- The first face map `π₁ : R₁ → R₂` as an `R₁`-linear map, where `R₂` is an
`R₁`-module via `π₁`. -/
noncomputable def π₁Linear :=
  Algebra.linearMap (realC A).R₁ (realC A).R₂

/-- `F2` as an `R₁`-linear endomorphism of `R₂` (using `π₁`), since `F2` fixes
the image of `π₁`. -/
noncomputable def F2Linear :=
  AlgHom.toLinearMap
    ({ F2 (Λ := Λ) A with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (F2_comp_π₁_eq (Λ := Λ) (A := A))) r } :
      (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₂)

@[simp]
lemma π₁Linear_apply (y : (realC A).R₁) :
    π₁Linear (A := A) y = (realC A).π₁ y := rfl

@[simp]
lemma F2Linear_apply (x : (realC A).R₂) :
    F2Linear (Λ := Λ) (A := A) x = F2 (Λ := Λ) A x := rfl

/-- The difference `id - F2`, whose kernel is the top-row equalizer. -/
noncomputable def idSubF2Linear :=
  (LinearMap.id : (realC A).R₂ →ₗ[(realC A).R₁] (realC A).R₂) - F2Linear (Λ := Λ) (A := A)

@[simp]
lemma idSubF2Linear_apply (x : (realC A).R₂) :
    idSubF2Linear (Λ := Λ) (A := A) x = x - F2 (Λ := Λ) A x := rfl

/-- The first row's ring-level equalizer, packaged as exactness:
`π₁` followed by `id - F2` is exact. -/
lemma π₁Linear_exact_idSubF2Linear :
    Function.Exact (π₁Linear (A := A)) (idSubF2Linear (Λ := Λ) (A := A)) :=
  Novikov.LinearAlgebra.algebraMap_exact_id_sub (F2Linear (Λ := Λ) (A := A))
    (fun y => congr_fun (congr_arg DFunLike.coe (F2_comp_π₁_eq (Λ := Λ) (A := A))) y)
    (fun x hx => novikovCosimplicialRing_frobenius_equalizer_π₁ A x hx)

/-- Coefficient formula for the face map `π₁₂ : R₂ → R₃` (substitution along
`Fin.castSucc`): it keeps the first two coordinates and forces the third to
vanish. -/
lemma realC_π₁₂_apply (f : (realC A).R₂) (d : Fin 3 → ↥(⊤ : AddSubgroup ℝ)) :
    ((realC A).π₁₂ f).coeff d =
      if d 2 = 0 then f.coeff (fun i : Fin 2 => d (Fin.castSucc i)) else 0 := by
  exact novikovCosimplicialRing_π₁₂_apply (⊤ : AddSubgroup ℝ) f d

/-- Ring-level fixed-point equalizer for the bottom row: a Frobenius-fixed
(`F3`) element of `R₃` lies in the image of `π₁₂`.  The proof mirrors
`novikovCosimplicialRing_frobenius_equalizer_π₁`, with the orbit dividing the
third coordinate by `Λ`. -/
lemma novikovCosimplicialRing_frobenius_equalizer_π₁₂ (x : (realC A).R₃)
    (h : F3 (Λ := Λ) A x = x) :
    ∃ y : (realC A).R₂, x = (realC A).π₁₂ y := by
  have hrel : ∀ d : Fin 3 → ↥(⊤ : AddSubgroup ℝ),
      x.coeff (scaleCoordinate (Λ := Λ) (2 : Fin 3) d) = x.coeff d := by
    intro d
    have hd := congrFun (congrArg NovikovSeries.coeff h) d
    change x.coeff (scaleCoordinate (Λ := Λ) (2 : Fin 3) d) = x.coeff d at hd
    exact hd
  have hvanish : ∀ d : Fin 3 → ↥(⊤ : AddSubgroup ℝ), d 2 ≠ 0 → x.coeff d = 0 :=
    fun d hd2 => coordinateFrobenius_fixed_vanish (2 : Fin 3) x.isNovikovSeries hrel hd2
  let castSucc : Fin 2 ↪ Fin 3 :=
    ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
  refine ⟨Novikov.restrictVariables castSucc x, ?_⟩
  apply NovikovSeries.ext
  intro d
  refine Eq.trans ?_ (realC_π₁₂_apply A (Novikov.restrictVariables castSucc x) d).symm
  by_cases hd2 : d 2 = 0
  · rw [ite_eq_left hd2]
    refine Eq.trans ?_ (Novikov.restrictVariables_apply castSucc x (fun i => d i.castSucc)).symm
    apply congrArg x.coeff
    symm
    funext i
    fin_cases i
    · exact Novikov.extendExponentByZero_apply_image castSucc
        (fun j : Fin 2 => d (Fin.castSucc j)) (0 : Fin 2)
    · exact Novikov.extendExponentByZero_apply_image castSucc
        (fun j : Fin 2 => d (Fin.castSucc j)) (1 : Fin 2)
    · rw [Novikov.extendExponentByZero_apply_of_not_mem]
      · exact hd2.symm
      · rintro ⟨i, hi⟩
        exact Fin.castSucc_ne_last i hi
  · exact (hvanish d hd2).trans (ite_eq_right hd2).symm

/-- The `R₂`-algebra structure on `R₃` via `π₁₂`, whose image is fixed by `F3`. -/
noncomputable local instance : Algebra (realC A).R₂ (realC A).R₃ := (realC A).π₁₂.toAlgebra

/-- The face map `π₁₂ : R₂ → R₃` as an `R₂`-linear map (with `R₃` an `R₂`-module
via `π₁₂`). -/
noncomputable def π₁₂Linear :=
  Algebra.linearMap (realC A).R₂ (realC A).R₃

/-- `F3` as an `R₂`-linear endomorphism of `R₃` (using `π₁₂`), since `F3` fixes
the image of `π₁₂`. -/
noncomputable def F3Linear :=
  AlgHom.toLinearMap
    ({ F3 (Λ := Λ) A with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (F3_comp_π₁₂_eq (Λ := Λ) (A := A))) r } :
      (realC A).R₃ →ₐ[(realC A).R₂] (realC A).R₃)

@[simp]
lemma π₁₂Linear_apply (y : (realC A).R₂) :
    π₁₂Linear (A := A) y = (realC A).π₁₂ y := rfl

@[simp]
lemma F3Linear_apply (x : (realC A).R₃) :
    F3Linear (Λ := Λ) (A := A) x = F3 (Λ := Λ) A x := rfl

/-- The difference `id - F3`, whose kernel is the bottom-row equalizer. -/
noncomputable def idSubF3Linear :=
  (LinearMap.id : (realC A).R₃ →ₗ[(realC A).R₂] (realC A).R₃) - F3Linear (Λ := Λ) (A := A)

@[simp]
lemma idSubF3Linear_apply (x : (realC A).R₃) :
    idSubF3Linear (Λ := Λ) (A := A) x = x - F3 (Λ := Λ) A x := rfl

/-- The bottom row's ring-level equalizer, packaged as exactness:
`π₁₂` followed by `id - F3` is exact. -/
lemma π₁₂Linear_exact_idSubF3Linear :
    Function.Exact (π₁₂Linear (A := A)) (idSubF3Linear (Λ := Λ) (A := A)) :=
  Novikov.LinearAlgebra.algebraMap_exact_id_sub (F3Linear (Λ := Λ) (A := A))
    (fun y => congr_fun (congr_arg DFunLike.coe (F3_comp_π₁₂_eq (Λ := Λ) (A := A))) y)
    (fun x hx => novikovCosimplicialRing_frobenius_equalizer_π₁₂ A x hx)

end RingFrobeniusEqualizer

end Novikov.Descent
