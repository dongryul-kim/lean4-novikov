module

public import Novikov.GPTDirect.Support
public import Novikov.Descent.Basic -- shake: keep (faces and their coefficients)
public import Novikov.Series.Restrict
public import Novikov.Series.Basic -- shake: keep (monomials)
public import Novikov.Series.Ring -- shake: keep (multiplication)
import Novikov.Series.Substitute -- shake: keep (substitution on monomials)
import Novikov.Series.Convolution -- shake: keep (finite convolution sums)
import Mathlib.Tactic.FinCases

/-!
# A separated factorization of the cocycle matrix

Take the coefficient of the middle variable in degree zero. A pair `(b,d)` with
`b + d = 0` contributes the `y^b` coefficient of `D(x,y)` times the `y^d`
coefficient of `D(y,z)`. We extract these coefficients by multiplying by a monomial
and restricting to an axis. Only exponents already in `Γ` are used.
-/

@[expose] public section

namespace Novikov.GPTDirect

open Descent NovikovSeries

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}
  {A : Type*} [CommRing A]

local notation "C" => novikovCosimplicialRing Γ A

/-- The one-variable monomial of degree `a` with coefficient one. -/
noncomputable def power (a : Γ) : (C).R₁ := monomial 1 fun _ => a

/-- Shift the second variable by `d`, then retain its degree-zero coefficient. -/
noncomputable def row (d : Γ) (f : (C).R₂) : (C).R₁ :=
  restrictFirstAxis ((C).π₂ (power d) * f)

lemma row_add (d : Γ) (f g : (C).R₂) : row d (f + g) = row d f + row d g := by
  unfold row
  rw [mul_add]
  exact map_add restrictFirstAxis _ _

lemma row_mul (d : Γ) (r : (C).R₁) (f : (C).R₂) :
    row d ((C).π₁ r * f) = r * row d f := by
  unfold row
  rw [mul_left_comm]
  let e : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  have h (x : NovikovSeries Γ (Fin 2) A) : restrictFirstAxis x = restrictVariables e x := by
    ext t
    rw [restrictFirstAxis_apply, restrictVariables_apply]
    apply congrArg x
    funext i
    fin_cases i
    · exact (extendExponentByZero_apply_image e t ()).symm
    · refine (extendExponentByZero_apply_of_not_mem e t 1 ?_).symm
      rintro ⟨_, h⟩
      exact (by decide : (0 : Fin 2) ≠ 1) h
  erw [h, h]
  exact restrictVariables_substitute_mul e r _

lemma row_second (d : Γ) (r : (C).R₁) :
    row d ((C).π₂ r) = algebraMapNovikov ((power (A := A) d * r).coeff 0) := by
  unfold row
  rw [← map_mul]
  generalize power d * r = s
  apply NovikovSeries.ext
  intro e
  erw [restrictFirstAxis_apply, algebraMapNovikov_apply, ← coeff_apply,
    novikovCosimplicialRing_π₂_apply Γ s]
  simp only [↓reduceIte]
  have h : e () = 0 ↔ e = 0 := ⟨fun he => funext fun _ => he, fun he => congrFun he ()⟩
  exact if_congr h rfl rfl

private lemma power_first (b : Γ) : (C).π₁ (power b) = monomial 1 ![b, 0] := by
  refine (substitute_monomial (fun _ : Unit => (0 : Fin 2)) (1 : A) (fun _ => b)).trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [pushExponents]

private lemma power_second (d : Γ) : (C).π₂ (power d) = monomial 1 ![0, d] := by
  refine (substitute_monomial (fun _ : Unit => (1 : Fin 2)) (1 : A) (fun _ => d)).trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [pushExponents]

private lemma shift_coeff (f : NovikovSeries Γ (Fin 2) A) (x y : Fin 2 → Γ) :
    (monomial (1 : A) x * f) (x + y) = f y :=
  (monomial_convolution 1 f AddMonoidHom.mul x y).trans (one_mul _)

private lemma row_coeff (f : (C).R₂) {b d : Γ} (h : b + d = 0) (a : Γ) :
    (row d f).coeff (fun _ => a) = f.coeff ![a, b] := by
  unfold row
  rw [power_second]
  erw [coeff_apply, restrictFirstAxis_apply]
  rw [show (fun i : Fin 2 => if i = 0 then a else 0) = ![0, d] + ![a, b] by
    funext i; fin_cases i <;> simp [add_comm d b, h]]
  exact shift_coeff _ _ _

private lemma column_coeff (g : (C).R₂) {b d : Γ} (h : b + d = 0) (c : Γ) :
    (restrictSecondAxis ((C).π₁ (power b) * g)).coeff (fun _ => c) = g.coeff ![d, c] := by
  rw [power_first]
  erw [coeff_apply, restrictSecondAxis_apply]
  rw [show (fun i : Fin 2 => if i = 0 then 0 else c) = ![b, 0] + ![d, c] by
    funext i; fin_cases i <;> simp [h]]
  exact shift_coeff _ _ _

private lemma separate_coeff (r s : (C).R₁) (e : Fin 2 → Γ) :
    ((C).π₁ r * (C).π₂ s).coeff e = r.coeff (fun _ => e 0) * s.coeff (fun _ => e 1) := by
  let p := ![e 0, (0 : Γ)]
  let q := ![(0 : Γ), e 1]
  refine (convolutionCoeff_eq_sum_of_subset ((C).π₁ r) ((C).π₂ s) AddMonoidHom.mul e
    {(p, q)} ?_ ?_).trans ?_
  · rintro ⟨u, v⟩ huv
    obtain ⟨he, hu, hv⟩ := (Set.Finite.mem_toFinset _).mp huv
    change ((C).π₁ r).coeff u ≠ 0 at hu
    change ((C).π₂ s).coeff v ≠ 0 at hv
    rw [novikovCosimplicialRing_π₁_apply] at hu
    rw [novikovCosimplicialRing_π₂_apply] at hv
    have hu₁ : u 1 = 0 := of_not_not fun h => hu (ite_eq_right h)
    have hv₀ : v 0 = 0 := of_not_not fun h => hv (ite_eq_right h)
    rw [Finset.mem_singleton]
    change u + v = e at he
    subst e
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [p, q, hu₁, hv₀]
  · intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    funext i; fin_cases i <;> simp [p, q]
  · rw [Finset.sum_singleton]
    change ((C).π₁ r).coeff p * ((C).π₂ s).coeff q = _
    rw [novikovCosimplicialRing_π₁_apply, novikovCosimplicialRing_π₂_apply,
      ite_eq_left (show p 1 = 0 from rfl), ite_eq_left (show q 0 = 0 from rfl)]
    rfl

private lemma middle_coeff (f g : (C).R₂) (W : Finset (Γ × Γ))
    (hW : ∀ w ∈ W, w.1 + w.2 = 0)
    (hw : ∀ p q, f.coeff p ≠ 0 → g.coeff q ≠ 0 → p 1 + q 0 = 0 → (p 1, q 0) ∈ W)
    (a c : Γ) :
    ((C).π₁₂ f * (C).π₂₃ g).coeff ![a, 0, c] =
      ∑ w ∈ W, f.coeff ![a, w.1] * g.coeff ![w.2, c] := by
  classical
  let pair (w : Γ × Γ) := (![a, w.1, (0 : Γ)], ![(0 : Γ), w.2, c])
  refine (convolutionCoeff_eq_sum_of_subset ((C).π₁₂ f) ((C).π₂₃ g) AddMonoidHom.mul
    ![a, 0, c] (W.image pair) ?_ ?_).trans ?_
  · rintro ⟨u, v⟩ huv
    obtain ⟨he, hu, hv⟩ := (Set.Finite.mem_toFinset _).mp huv
    change ((C).π₁₂ f).coeff u ≠ 0 at hu
    change ((C).π₂₃ g).coeff v ≠ 0 at hv
    rw [novikovCosimplicialRing_π₁₂_apply] at hu
    rw [novikovCosimplicialRing_π₂₃_apply] at hv
    have hu₂ : u 2 = 0 := of_not_not fun h => hu (ite_eq_right h)
    have hv₀ : v 0 = 0 := of_not_not fun h => hv (ite_eq_right h)
    rw [ite_eq_left hu₂] at hu
    rw [ite_eq_left hv₀] at hv
    change u + v = ![a, 0, c] at he
    refine Finset.mem_image.mpr ⟨(u 1, v 1), hw _ _ hu hv (congrFun he 1), ?_⟩
    have hu₀ : u 0 = a := by simpa [hv₀] using congrFun he 0
    have hv₂ : v 2 = c := by simpa [hu₂] using congrFun he 2
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [pair, hu₂, hv₀, hu₀, hv₂]
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    funext i; fin_cases i <;> simp [pair, hW w hw]
  · have inj : Function.Injective pair := fun _ _ h =>
      Prod.ext (congrFun (congrArg Prod.fst h) 1) (congrFun (congrArg Prod.snd h) 1)
    rw [Finset.sum_image inj.injOn]
    refine Finset.sum_congr rfl fun w _ => ?_
    change ((C).π₁₂ f).coeff (pair w).1 * ((C).π₂₃ g).coeff (pair w).2 = _
    rw [novikovCosimplicialRing_π₁₂_apply, novikovCosimplicialRing_π₂₃_apply]
    rw [ite_eq_left (show (pair w).1 2 = 0 from rfl), ite_eq_left (show (pair w).2 0 = 0 from rfl)]
    congr 2 <;> funext i <;> fin_cases i <;> rfl

/-- The matrix entries split into a finite sum of products of one-variable series. -/
theorem factor_cocycle {J : Type*} [Fintype J] (D : J → J → (C).R₂)
    (hc : ∀ i j, (C).π₁₃ (D i j) = ∑ k, (C).π₁₂ (D k j) * (C).π₂₃ (D i k)) :
    ∃ W : Finset (Γ × Γ), ∀ i j, D i j = ∑ k, ∑ w ∈ W,
      (C).π₁ (row w.2 (D k j)) * (C).π₂ (restrictSecondAxis ((C).π₁ (power w.1) * D i k)) := by
  obtain ⟨W, hW, hw⟩ := exists_middle_pairs D hc
  refine ⟨W, fun i j => NovikovSeries.ext fun e => ?_⟩
  let v := ![e 0, (0 : Γ), e 1]
  have h := congrArg (fun z : (C).R₃ => z.coeff v) (hc i j)
  rw [novikovCosimplicialRing_π₁₃_apply, ite_eq_left (show v 1 = 0 from rfl),
    show (fun t : Fin 2 => if t = 0 then v 0 else v 2) = e by funext t; fin_cases t <;> rfl] at h
  erw [coeff_apply (f := ∑ k, (C).π₁₂ (D k j) * (C).π₂₃ (D i k)), coeff_sum] at h
  erw [← coeff_apply, h, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [← coeff_apply, middle_coeff _ _ W hW (hw i j k), coeff_sum]
  refine Finset.sum_congr rfl fun w h => ?_
  erw [← coeff_apply, separate_coeff, row_coeff _ (hW w h), column_coeff _ (hW w h)]

end Novikov.GPTDirect
