module

public import Novikov.Descent.Abstract.Constant -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.FullFaithful
public import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
public import Novikov.Series.Substitute
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Novikov descent data

A Novikov descent datum is a descent datum for the cosimplicial ring
of Novikov series in 1, 2, and 3 variables.
-/

@[expose] public section

namespace Novikov.Descent

open CategoryTheory Novikov TensorProduct
open Novikov.Descent.Abstract

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]

/-- Compatibility alias for the series-level substitution lemma. -/
alias pushExponents_apply_of_injective := Novikov.pushExponents_apply_of_injective

/-- Compatibility alias for the series-level substitution lemma. -/
alias pushExponents_eq_zero_of_not_mem := Novikov.pushExponents_eq_zero_of_not_mem

/-- Compatibility alias for the series-level substitution coefficient formula. -/
alias substitute_apply_of_injective := Novikov.substitute_apply_of_injective

/-- Compatibility alias for the series-level constant-substitution formula. -/
alias substitute_const_apply := Novikov.substitute_const_apply

/-- Compatibility alias for the series-level singleton-complement formula. -/
alias substitute_apply_singleton_compl := Novikov.substitute_apply_singleton_compl

/-- The cosimplicial ring of Novikov series.

```
       π₁
  R₁ ------> R₂
       π₂

           π₁₂
         ------>
  R₁  →  R₂  π₁₃  R₃
         ------>
           π₂₃

  R₁ ------> R₃
       ρ₁, ρ₂, ρ₃
```

where `R₁ = A((t))`, `R₂ = A((t))((u))`, `R₃ = A((t))((u))((v))`. -/
noncomputable def novikovCosimplicialRing (Γ : S) (A : Type*) [CommRing A] :
    CosimplicialRing where
  R₁ := NovikovSeries Γ Unit A
  R₂ := NovikovSeries Γ (Fin 2) A
  R₃ := NovikovSeries Γ (Fin 3) A
  π₁ := substituteRingHom (Γ := Γ) (A := A) (fun _ : Unit => (0 : Fin 2))
  π₂ := substituteRingHom (Γ := Γ) (A := A) (fun _ : Unit => (1 : Fin 2))
  π₁₂ := substituteRingHom (Γ := Γ) (A := A) Fin.castSucc
  π₁₃ := substituteRingHom (Γ := Γ) (A := A) (Fin.succAbove 1)
  π₂₃ := substituteRingHom (Γ := Γ) (A := A) Fin.succ
  π₁₃_π₁_eq_π₁₂_π₁ := by
    apply RingHom.ext; intro x
    simp only [RingHom.coe_comp, Function.comp_apply, substituteRingHom]
    have h : (Fin.succAbove 1) ∘ (fun _ : Unit => (0 : Fin 2)) =
        Fin.castSucc ∘ (fun _ : Unit => (0 : Fin 2)) := by
      ext ⟨⟩; decide
    calc
      substitute (Fin.succAbove 1) (substitute (fun _ : Unit => (0 : Fin 2)) x)
          = substitute ((Fin.succAbove 1) ∘ (fun _ : Unit => (0 : Fin 2))) x := by
        rw [← substitute_comp]
      _ = substitute (Fin.castSucc ∘ (fun _ : Unit => (0 : Fin 2))) x := by rw [h]
      _ = substitute Fin.castSucc (substitute (fun _ : Unit => (0 : Fin 2)) x) := by
        rw [substitute_comp]
  π₁₂_π₂_eq_π₂₃_π₁ := by
    apply RingHom.ext; intro x
    simp only [RingHom.coe_comp, Function.comp_apply, substituteRingHom]
    have h : Fin.castSucc ∘ (fun _ : Unit => (1 : Fin 2)) =
        Fin.succ ∘ (fun _ : Unit => (0 : Fin 2)) := by
      ext ⟨⟩; decide
    calc
      substitute Fin.castSucc (substitute (fun _ : Unit => (1 : Fin 2)) x)
          = substitute (Fin.castSucc ∘ (fun _ : Unit => (1 : Fin 2))) x := by
        rw [← substitute_comp]
      _ = substitute (Fin.succ ∘ (fun _ : Unit => (0 : Fin 2))) x := by rw [h]
      _ = substitute Fin.succ (substitute (fun _ : Unit => (0 : Fin 2)) x) := by
        rw [substitute_comp]
  π₁₃_π₂_eq_π₂₃_π₂ := by
    apply RingHom.ext; intro x
    simp only [RingHom.coe_comp, Function.comp_apply, substituteRingHom]
    have h : (Fin.succAbove 1) ∘ (fun _ : Unit => (1 : Fin 2)) =
        Fin.succ ∘ (fun _ : Unit => (1 : Fin 2)) := by
      ext ⟨⟩; decide
    calc
      substitute (Fin.succAbove 1) (substitute (fun _ : Unit => (1 : Fin 2)) x)
          = substitute ((Fin.succAbove 1) ∘ (fun _ : Unit => (1 : Fin 2))) x := by
        rw [← substitute_comp]
      _ = substitute (Fin.succ ∘ (fun _ : Unit => (1 : Fin 2))) x := by rw [h]
      _ = substitute Fin.succ (substitute (fun _ : Unit => (1 : Fin 2)) x) := by
        rw [substitute_comp]

/-- The real-exponent Novikov cosimplicial ring used throughout concrete
Novikov descent. -/
noncomputable abbrev realC (A : Type*) [CommRing A] :=
  novikovCosimplicialRing (⊤ : AddSubgroup ℝ) A

/-- The level-two ring as an algebra over the level-one ring through `π₂`.
Importing modules activate this instance locally when they use the second-face
base change. -/
noncomputable local instance instAlgebraR₁RealCR₂ (A : Type*) [CommRing A] :
    Algebra (realC A).R₁ (realC A).R₂ :=
  (realC A).π₂.toAlgebra

/-- The level-three ring as an algebra over the level-one ring through `ρ₃`.
Importing modules activate this instance locally for the second-face equalizer. -/
noncomputable local instance instAlgebraR₁RealCR₃ (A : Type*) [CommRing A] :
    Algebra (realC A).R₁ (realC A).R₃ :=
  (realC A).ρ₃.toAlgebra

section CoefficientFormulas

variable (Γ : S) {A : Type*} [CommRing A]

/-- Coefficient formula for the first face map `π₁ : R₁ → R₂`: it sends a
one-variable series to the same series in the first coordinate, with the
second coordinate forced to vanish. -/
lemma novikovCosimplicialRing_π₁_apply (f : (novikovCosimplicialRing Γ A).R₁)
    (d : Fin 2 → Γ) :
    ((novikovCosimplicialRing Γ A).π₁ f).val d =
      if d 1 = 0 then f.val (fun _ : Unit => d 0) else 0 := by
  change NovikovSeries Γ Unit A at f
  change (substitute (fun _ : Unit => (0 : Fin 2)) f).val d = _
  rw [substitute_const_apply (0 : Fin 2) f d]
  have hcond : (∀ j : Fin 2, j ≠ 0 → d j = 0) ↔ d 1 = 0 := by
    constructor
    · intro h; exact h 1 (by decide)
    · intro h j hj; fin_cases j
      · exact (hj rfl).elim
      · exact h
  simp only [hcond]

/-- Coefficient formula for the second face map `π₂ : R₁ → R₂`. -/
lemma novikovCosimplicialRing_π₂_apply (f : (novikovCosimplicialRing Γ A).R₁)
    (d : Fin 2 → Γ) :
    ((novikovCosimplicialRing Γ A).π₂ f).val d =
      if d 0 = 0 then f.val (fun _ : Unit => d 1) else 0 := by
  change NovikovSeries Γ Unit A at f
  change (substitute (fun _ : Unit => (1 : Fin 2)) f).val d = _
  rw [substitute_const_apply (1 : Fin 2) f d]
  have hcond : (∀ j : Fin 2, j ≠ 1 → d j = 0) ↔ d 0 = 0 := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h j hj; fin_cases j
      · exact h
      · exact (hj rfl).elim
  simp only [hcond]

/-- Coefficient formula for `π₁₂ : R₂ → R₃`: it keeps the first two
coordinates and forces the third coordinate to vanish. -/
lemma novikovCosimplicialRing_π₁₂_apply
    (f : (novikovCosimplicialRing Γ A).R₂) (d : Fin 3 → Γ) :
    ((novikovCosimplicialRing Γ A).π₁₂ f).val d =
      if d 2 = 0 then f.val (fun i : Fin 2 => d (Fin.castSucc i)) else 0 := by
  change (substitute Fin.castSucc f).val d = _
  rw [substitute_apply_singleton_compl (Fin.castSucc_injective 2) 2 (by decide) f d]

/-- Coefficient formula for `π₁₃ : R₂ → R₃`. -/
lemma novikovCosimplicialRing_π₁₃_apply (f : (novikovCosimplicialRing Γ A).R₂)
    (d : Fin 3 → Γ) :
    ((novikovCosimplicialRing Γ A).π₁₃ f).val d =
      if d 1 = 0 then f.val (fun i : Fin 2 => if i = 0 then d 0 else d 2) else 0 := by
  change (substitute (Fin.succAbove 1) f).val d = _
  rw [substitute_apply_singleton_compl Fin.succAbove_right_injective 1 (by decide) f d,
    show (fun i : Fin 2 => d (Fin.succAbove 1 i)) =
      (fun i : Fin 2 => if i = 0 then d 0 else d 2) by ext i; fin_cases i <;> rfl]

/-- Coefficient formula for `π₂₃ : R₂ → R₃`. -/
lemma novikovCosimplicialRing_π₂₃_apply (f : (novikovCosimplicialRing Γ A).R₂)
    (d : Fin 3 → Γ) :
    ((novikovCosimplicialRing Γ A).π₂₃ f).val d =
      if d 0 = 0 then f.val (fun i : Fin 2 => if i = 0 then d 1 else d 2) else 0 := by
  change (substitute Fin.succ f).val d = _
  rw [substitute_apply_singleton_compl (fun _ _ h => Fin.succ_injective _ h) 0 (by decide) f d,
    show (fun i : Fin 2 => d (Fin.succ i)) =
      (fun i : Fin 2 => if i = 0 then d 1 else d 2) by ext i; fin_cases i <;> rfl]

/-- `ρ₁ = π₁₂ ∘ π₁` is substitution along the constant map `Unit → Fin 3` at `0`. -/
lemma novikovCosimplicialRing_ρ₁_eq_substitute (f : (novikovCosimplicialRing Γ A).R₁) :
    (novikovCosimplicialRing Γ A).ρ₁ f = substitute (fun _ : Unit => (0 : Fin 3)) f := by
  exact (substitute_comp (fun _ : Unit => (0 : Fin 2)) Fin.castSucc f).symm

/-- `ρ₂ = π₂₃ ∘ π₁` is substitution along the constant map `Unit → Fin 3` at `1`. -/
lemma novikovCosimplicialRing_ρ₂_eq_substitute (f : (novikovCosimplicialRing Γ A).R₁) :
    (novikovCosimplicialRing Γ A).ρ₂ f = substitute (fun _ : Unit => (1 : Fin 3)) f := by
  exact (substitute_comp (fun _ : Unit => (0 : Fin 2)) Fin.succ f).symm

/-- `ρ₃ = π₂₃ ∘ π₂` is substitution along the constant map `Unit → Fin 3` at `2`. -/
lemma novikovCosimplicialRing_ρ₃_eq_substitute (f : (novikovCosimplicialRing Γ A).R₁) :
    (novikovCosimplicialRing Γ A).ρ₃ f = substitute (fun _ : Unit => (2 : Fin 3)) f := by
  exact (substitute_comp (fun _ : Unit => (1 : Fin 2)) Fin.succ f).symm

/-- Coefficient formula for `ρ₃ : R₁ → R₃`. -/
lemma novikovCosimplicialRing_ρ₃_apply (f : (novikovCosimplicialRing Γ A).R₁)
    (d : Fin 3 → Γ) :
    ((novikovCosimplicialRing Γ A).ρ₃ f).val d =
      if d 0 = 0 ∧ d 1 = 0 then f.val (fun _ : Unit => d 2) else 0 := by
  rw [novikovCosimplicialRing_ρ₃_eq_substitute]
  erw [substitute_const_apply (2 : Fin 3) f d]
  have hcond : (∀ j : Fin 3, j ≠ 2 → d j = 0) ↔ (d 0 = 0 ∧ d 1 = 0) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
    · intro h j hj; fin_cases j
      · exact h.1
      · exact h.2
      · exact (hj rfl).elim
  simp only [hcond]

/-- Coefficient formula for `ρ₁ : R₁ → R₃`. -/
lemma novikovCosimplicialRing_ρ₁_apply (f : (novikovCosimplicialRing Γ A).R₁)
    (d : Fin 3 → Γ) :
    ((novikovCosimplicialRing Γ A).ρ₁ f).val d =
      if d 1 = 0 ∧ d 2 = 0 then f.val (fun _ : Unit => d 0) else 0 := by
  rw [novikovCosimplicialRing_ρ₁_eq_substitute]
  erw [substitute_const_apply (0 : Fin 3) f d]
  have hcond : (∀ j : Fin 3, j ≠ 0 → d j = 0) ↔ (d 1 = 0 ∧ d 2 = 0) := by
    constructor
    · intro h; exact ⟨h 1 (by decide), h 2 (by decide)⟩
    · intro h j hj; fin_cases j
      · exact (hj rfl).elim
      · exact h.1
      · exact h.2
  simp only [hcond]

/-- Coefficient formula for `ρ₂ : R₁ → R₃`. -/
lemma novikovCosimplicialRing_ρ₂_apply (f : (novikovCosimplicialRing Γ A).R₁)
    (d : Fin 3 → Γ) :
    ((novikovCosimplicialRing Γ A).ρ₂ f).val d =
      if d 0 = 0 ∧ d 2 = 0 then f.val (fun _ : Unit => d 1) else 0 := by
  rw [novikovCosimplicialRing_ρ₂_eq_substitute]
  erw [substitute_const_apply (1 : Fin 3) f d]
  have hcond : (∀ j : Fin 3, j ≠ 1 → d j = 0) ↔ (d 0 = 0 ∧ d 2 = 0) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 2 (by decide)⟩
    · intro h j hj; fin_cases j
      · exact h.1
      · exact (hj rfl).elim
      · exact h.2
  simp only [hcond]

end CoefficientFormulas

/-- The extended cosimplicial ring of Novikov series, with `R₀ = A` and
`π₀ = algebraMapNovikov : A → A((t))`. -/
noncomputable def novikovExtendedCosimplicialRing (Γ : S) (A : Type*) [CommRing A] :
    ExtendedCosimplicialRing where
  toCosimplicialRing := novikovCosimplicialRing Γ A
  R₀ := A
  π₀ := algebraMapNovikov
  π₁_π₀_eq_π₂_π₀ := by
    ext a
    change substituteRingHom _ (algebraMapNovikov a) = substituteRingHom _ (algebraMapNovikov a)
    simp only [substituteRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      substitute_algebraMap]

/-- The equalizer of the two face maps `π₁, π₂` in the Novikov cosimplicial ring
is exactly the image of `algebraMapNovikov`. If a series is the same whether we
embed it as the first or second variable, it must be a constant series. -/
lemma novikovCosimplicialRing_equalizer (Γ : S) {A : Type*} [CommRing A]
    (x : NovikovSeries Γ Unit A)
    (h : (novikovCosimplicialRing Γ A).π₁ x = (novikovCosimplicialRing Γ A).π₂ x) :
    ∃ a : A, x = algebraMapNovikov a := by
  refine ⟨x.val 0, ?_⟩
  ext d
  rw [algebraMapNovikov_apply]
  by_cases hd : d = 0
  · rw [hd, ite_eq_left rfl]
  · rw [ite_eq_right hd]
    -- Evaluate `π₁ x = π₂ x` at the exponent `![d (), 0]`: the `π₁` side reads off
    -- `x.val d`, the `π₂` side vanishes because its first coordinate `d () ≠ 0`.
    have hd' : d () ≠ 0 := fun h0 => hd (funext fun _ => h0)
    have hval := congr_fun (congr_arg Subtype.val h) (![d (), 0])
    erw [novikovCosimplicialRing_π₁_apply Γ x ![d (), 0],
      novikovCosimplicialRing_π₂_apply Γ x ![d (), 0]] at hval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at hval
    exact hval.trans (ite_eq_right hd')

/-- A Novikov descent datum is a descent datum for the Novikov cosimplicial ring. -/
abbrev NovikovDescentDatum (Γ : S) (A : Type*) [CommRing A] :=
  DescentDatum (novikovCosimplicialRing Γ A)

/-- The constant-descent functor from finite projective `A`-modules to Novikov descent data. -/
noncomputable def vectToNovikovDescent (Γ : S) (A : Type*) [CommRing A] :
    Novikov.Miscellany.FiniteProjectiveModule A ⥤ NovikovDescentDatum Γ A :=
  constantDescentDatumFunctor (novikovExtendedCosimplicialRing Γ A)

/-- A Novikov descent datum is constant when the underlying abstract descent
datum for the extended Novikov cosimplicial ring is constant. -/
abbrev NovikovDescentDatum.IsConstant (Γ : S) (A : Type*) [CommRing A]
    (M : NovikovDescentDatum Γ A) : Prop :=
  Abstract.DescentDatum.IsConstant (novikovExtendedCosimplicialRing Γ A) M

/-- Bridge between the concrete constancy predicate and the old existential
spelling via `vectToNovikovDescent`. -/
lemma NovikovDescentDatum.isConstant_iff_exists (Γ : S) (A : Type*) [CommRing A]
    (M : NovikovDescentDatum Γ A) :
    NovikovDescentDatum.IsConstant Γ A M ↔
      ∃ P : Novikov.Miscellany.FiniteProjectiveModule A,
        Nonempty (M ≅ (vectToNovikovDescent Γ A).obj P) := by
  rfl

lemma algebraMapNovikov_injective (Γ : S) (A : Type*) [CommRing A] :
    Function.Injective (algebraMapNovikov : A → NovikovSeries Γ Unit A) :=
  Novikov.algebraMapNovikov_injective

lemma novikovExtendedCosimplicialRing_equalizer_bijective (Γ : S) (A : Type*) [CommRing A] :
    let E := novikovExtendedCosimplicialRing Γ A
    Function.Bijective (equalizerMap E) := by
  intro E
  constructor
  · intro a b h
    apply_fun Subtype.val at h
    apply algebraMapNovikov_injective Γ A
    exact h
  · rintro ⟨x, h⟩
    rcases novikovCosimplicialRing_equalizer Γ x h with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha.symm⟩

/-- The coefficient ring of the Novikov extended cosimplicial ring is
isomorphic to the equalizer of its two face maps. -/
noncomputable def novikovEqualizerRingEquiv (Γ : S) (A : Type*) [CommRing A] :
    A ≃+* ↥((novikovCosimplicialRing Γ A).π₁.eqLocus (novikovCosimplicialRing Γ A).π₂) :=
  equalizerRingEquiv (novikovExtendedCosimplicialRing Γ A)
    (novikovExtendedCosimplicialRing_equalizer_bijective Γ A)

/-- The equalizer ring equivalence of the Novikov extended cosimplicial ring is
computed by the augmentation. -/
lemma novikovEqualizerRingEquiv_apply (Γ : S) (A : Type*) [CommRing A] (a : A) :
    ((novikovEqualizerRingEquiv Γ A a :
        ↥((novikovCosimplicialRing Γ A).π₁.eqLocus (novikovCosimplicialRing Γ A).π₂)) :
      (novikovCosimplicialRing Γ A).R₁) =
      (algebraMapNovikov a : (novikovCosimplicialRing Γ A).R₁) := by
  rw [novikovEqualizerRingEquiv]
  exact equalizerRingEquiv_apply (novikovExtendedCosimplicialRing Γ A)
    (novikovExtendedCosimplicialRing_equalizer_bijective Γ A) a

/-- The constant-descent functor from finite projective `A`-modules to Novikov
descent data is fully faithful. -/
noncomputable def vectToNovikovDescentFullyFaithful (Γ : S) (A : Type*) [CommRing A] :
    (vectToNovikovDescent Γ A).FullyFaithful :=
  constantDescentDatumFunctorFullyFaithful
    (novikovExtendedCosimplicialRing Γ A)
    (novikovExtendedCosimplicialRing_equalizer_bijective Γ A)

end Novikov.Descent
