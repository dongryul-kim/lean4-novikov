module

public import Novikov.GPTDirect.Factorization
public import Novikov.Descent.Basic -- shake: keep (Novikov descent)
public import Novikov.Descent.Abstract.Basic -- shake: keep (generator map)
import Novikov.Descent.Abstract.Semilinear
import Novikov.Descent.Abstract.Pullback -- shake: keep (triple overlap)
import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face identities)
import Novikov.LinearAlgebra.BaseChange -- shake: keep (base change units)
public import Novikov.LinearAlgebra.Projective.Coordinates
import Novikov.Series.Basic -- shake: keep (coefficients)
import Novikov.Series.Restrict -- shake: keep (restriction to a face)
import Novikov.Series.Ring -- shake: keep (constant series)
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Fixed generators and dual coordinates for Novikov descent

Write the descent map in any finite dual system, not necessarily a basis. Restricting
its cocycle to degree zero in the first variable gives a projection onto fixed sections.
Applying this projection to monomial multiples of the generators gives the columns in
the separated factorization. The rows are linear forms taking constant values on fixed
sections. Together they give a new dual system adapted to the descent datum.
-/

@[expose] public section

namespace Novikov.GPTDirect

open Descent Descent.Abstract LinearAlgebra

section Abstract

variable {C : CosimplicialRing} (M : DescentDatum C)
  {J : Type*} [Fintype J] (b : J → M.M) (l : J → Module.Dual C.R₁ M.M)
  (hb : ∀ m, m = ∑ j, l j m • b j)

/-- A scalar coordinate of the transition on `m`. -/
noncomputable def entry (u : Module.Dual C.R₁ M.M) : M.M →ₛₗ[C.π₁] C.R₂ :=
  (baseChangeDual C.π₂ u).comp M.delta

include hb

private lemma delta_sum (m : M.M) :
    M.delta m = ∑ j, entry M (l j) m • baseChangeUnit C.π₂ (b j) :=
  eq_sum_baseChangeDual_smul C.π₂ b l hb _

private lemma entry_cocycle (u : Module.Dual C.R₁ M.M) (m : M.M) :
    C.π₁₃ (entry M u m) = ∑ j, C.π₁₂ (entry M (l j) m) * C.π₂₃ (entry M u (b j)) := by
  have star (f : C.R₂ →+* C.R₃) (g : π₂s C M.M →ₛₗ[f] ρ₃s C M.M)
      (hf : C.ρ₃ = f.comp C.π₂)
      (hg : ∀ x, g (baseChangeUnit C.π₂ x) = baseChangeUnit C.ρ₃ x) (x : π₂s C M.M) :
      baseChangeDual C.ρ₃ u (g x) = f (baseChangeDual C.π₂ u x) := by
    rw [eq_sum_baseChangeDual_smul C.π₂ b l hb x]
    simp only [map_sum, map_smulₛₗ, hg, smul_eq_mul, baseChangeDual_unit, map_mul]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (RingHom.congr_fun hf (u (b j)))
  change C.π₁₃ (baseChangeDual C.π₂ u (M.delta m)) = _
  rw [← star C.π₁₃ _ C.ρ₃_eq_π₁₃_π₂ (C.π₁₃Star_unit M.M), M.π₁₃Star_delta,
    delta_sum M b l hb m]
  simp only [map_sum, map_smulₛₗ, M.recoverBottomMap_unit, smul_eq_mul,
    star C.π₂₃ _ C.ρ₃_eq_π₂₃_π₂ (C.π₂₃Star_unit M.M)]
  rfl

end Abstract

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S} {A : Type*} [CommRing A]

local notation "C" => novikovCosimplicialRing Γ A

private def lastTwo : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩

private lemma extend_lastTwo (p : Fin 2 → Γ) :
    extendExponentByZero lastTwo p = ![0, p 0, p 1] := by
  funext i
  fin_cases i
  · refine extendExponentByZero_apply_of_not_mem lastTwo p 0 ?_
    rintro ⟨j, h⟩
    exact Fin.succ_ne_zero j h
  · exact extendExponentByZero_apply_image lastTwo p 0
  · exact extendExponentByZero_apply_image lastTwo p 1

private lemma restrict₁₃ (f : (C).R₂) :
    restrictVariables lastTwo ((C).π₁₃ f) = (C).π₂ (restrictSecondAxis f) := by
  apply NovikovSeries.ext
  intro p
  erw [restrictVariables_apply, extend_lastTwo, ← NovikovSeries.coeff_apply,
    novikovCosimplicialRing_π₁₃_apply]
  change _ = ((C).π₂ (restrictSecondAxis f)).coeff p
  erw [novikovCosimplicialRing_π₂_apply, NovikovSeries.coeff_apply (restrictSecondAxis f),
    restrictSecondAxis_apply]
  rfl

private lemma restrict₁₂ (f : (C).R₂) :
    restrictVariables lastTwo ((C).π₁₂ f) = (C).π₁ (restrictSecondAxis f) := by
  apply NovikovSeries.ext
  intro p
  erw [restrictVariables_apply, extend_lastTwo, ← NovikovSeries.coeff_apply,
    novikovCosimplicialRing_π₁₂_apply]
  change _ = ((C).π₁ (restrictSecondAxis f)).coeff p
  erw [novikovCosimplicialRing_π₁_apply, NovikovSeries.coeff_apply (restrictSecondAxis f),
    restrictSecondAxis_apply]
  refine if_congr Iff.rfl ?_ rfl
  apply congrArg f.coeff
  funext i
  fin_cases i <;> rfl

private lemma restrict_product (f g : (C).R₂) :
    restrictVariables lastTwo ((C).π₁₂ f * (C).π₂₃ g) = (C).π₁ (restrictSecondAxis f) * g := by
  erw [mul_comm, mul_comm _ g, ← restrict₁₂]
  exact restrictVariables_substitute_mul lastTwo g ((C).π₁₂ f)

variable (M : NovikovDescentDatum Γ A) {J : Type*} [Fintype J]
  (b : J → M.M) (l : J → Module.Dual (novikovCosimplicialRing Γ A).R₁ M.M)
  (hb : ∀ m, m = ∑ j, l j m • b j)

/-- Take the constant term in the source variable of the transition of `m`. -/
noncomputable def project (m : M.M) : M.M :=
  ∑ j, (show (C).R₁ from restrictSecondAxis (entry M (l j) m)) • b j

include hb in
private lemma project_coord (u : Module.Dual (C).R₁ M.M) (m : M.M) :
    u (project M b l m) = restrictSecondAxis (entry M u m) := by
  change _ = restrictSecondAxis (baseChangeDual (C).π₂ u (M.delta m))
  rw [delta_sum M b l hb m]
  simp only [project, map_sum, map_smul, smul_eq_mul, baseChangeDual_unit]
  erw [map_sum (restrictSecondAxis (Γ := Γ) (A := A))]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_smul, smul_eq_mul, mul_comm, mul_comm _ ((C).π₂ _)]
  exact (restrictSecondAxis_substitute_mul _ _).symm

include hb in
private lemma entry_project (u : Module.Dual (C).R₁ M.M) (m : M.M) :
    entry M u (project M b l m) = (C).π₂ (restrictSecondAxis (entry M u m)) := by
  rw [← restrict₁₃, entry_cocycle M b l hb]
  unfold project
  erw [map_sum, map_sum (restrictVariables (Γ := Γ) (A := A) lastTwo)]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_smulₛₗ, smul_eq_mul, restrict_product]

include hb in
lemma project_fixed (m : M.M) : project M b l m ∈ M.fixedSections := by
  rw [M.mem_fixedSections]
  rw [delta_sum M b l hb, eq_sum_baseChangeDual_smul (C).π₂ b l hb
    (baseChangeUnit (C).π₂ (project M b l m))]
  simp only [entry_project M b l hb, baseChangeDual_unit, project_coord M b l hb]

/-- A shifted target coefficient of a scalar coordinate is linear in the source. -/
noncomputable def functional (u : Module.Dual (C).R₁ M.M) (d : Γ) : Module.Dual (C).R₁ M.M where
  toFun m := row d (entry M u m)
  map_add' x y := by rw [map_add, row_add]
  map_smul' r x := by rw [map_smulₛₗ, smul_eq_mul, row_mul]; rfl

lemma functional_fixed (u : Module.Dual (C).R₁ M.M) (d : Γ) (x : M.fixedSections) :
    ∃ a : A, functional M u d x.val = algebraMapNovikov a := by
  have h : entry M u x.val = (C).π₂ (u x.val) := by
    change baseChangeDual (C).π₂ u (M.delta x.val) = _
    rw [(M.mem_fixedSections _).mp x.property, baseChangeDual_unit]
  change ∃ a : A, row d (entry M u x.val) = algebraMapNovikov a
  rw [h, row_second]
  exact ⟨_, rfl⟩

include hb in
private lemma eq_of_entry_eq {x y : M.M} (h : ∀ j, entry M (l j) x = entry M (l j) y) :
    x = y := by
  have he : M.delta x = M.delta y := by
    rw [delta_sum M b l hb x, delta_sum M b l hb y]
    simp only [h]
  have hu : baseChangeUnit (C).π₁ x = baseChangeUnit (C).π₁ y := M.φ.injective he
  have hl (j : J) : l j x = l j y := by
    have hf := congrArg (baseChangeDual (C).π₁ (l j)) hu
    rw [baseChangeDual_unit, baseChangeDual_unit] at hf
    exact substitute_injective (fun _ : Unit => (0 : Fin 2))
      (fun _ _ _ => Subsingleton.elim _ _) hf
  rw [hb x, hb y]
  simp only [hl]

include hb in
/-- The fixed columns and the rows of the factorization form a finite dual system. -/
theorem exists_fixed_coordinates :
    ∃ (W : Finset (Γ × Γ)) (p : J × W → M.fixedSections)
      (q : J × W → Module.Dual (C).R₁ M.M),
      (∀ m, m = ∑ i, q i m • (p i).val) ∧
      ∀ i (x : M.fixedSections), ∃ a : A, q i x.val = algebraMapNovikov a := by
  let D := fun i j => entry M (l i) (b j)
  obtain ⟨W, hW⟩ := factor_cocycle D (fun i j => entry_cocycle M b l hb (l i) (b j))
  let p (i : J × W) : M.fixedSections :=
    ⟨_, project_fixed M b l hb (power (A := A) i.2.val.1 • b i.1)⟩
  let q (i : J × W) := functional M (l i.1) i.2.val.2
  refine ⟨W, p, q, ?_, fun i => functional_fixed M _ _⟩
  have gen (j : J) : b j = ∑ t, q t (b j) • (p t).val := by
    refine eq_of_entry_eq M b l hb fun i => ?_
    rw [Fintype.sum_prod_type, map_sum]
    refine (hW i j).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Finset.sum_subtype W (fun _ => Iff.rfl), map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smulₛₗ, smul_eq_mul]
    dsimp only [p]
    rw [entry_project M b l hb, map_smulₛₗ, smul_eq_mul]
    rfl
  intro m
  conv_lhs => rw [hb m]
  conv_rhs => rw [hb m]
  simp only [map_sum, map_smul, Finset.sum_smul, smul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j =>
    (l j m * q i (b j)) • (p i).val)]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [gen j, Finset.smul_sum]
  simp only [mul_smul]

end Novikov.GPTDirect
