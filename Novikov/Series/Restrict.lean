module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
import Novikov.Series.Convolution -- shake: keep (contributing exponent pairs)
public import Novikov.Series.Map -- shake: keep (coefficientwise maps)
public import Novikov.Series.Ring -- shake: keep (multiplication of series)
public import Novikov.Series.Substitute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# Restriction to coordinate subspaces

This file defines the additive restriction of a Novikov series along an
embedding of finite variable sets. Exponent vectors are extended by zero on
omitted coordinates, so the resulting series retains exactly the coefficients
on the corresponding coordinate subspace.
-/

@[expose] public section

namespace Novikov

variable {ι ι' A B : Type*}
variable {S : Type*} [SetLike S ℝ] {Γ : S}

section Restrict

variable [ZeroMemClass S ℝ]

/-- Extend an exponent vector along an embedding of variable sets, assigning
zero to every omitted coordinate. -/
noncomputable def extendExponentByZero (f : ι ↪ ι') : (ι → Γ) ↪ (ι' → Γ) where
  toFun d := Function.extend f d 0
  inj' := Function.extend_injective f.injective (0 : ι' → Γ)

@[simp]
lemma extendExponentByZero_apply_image (f : ι ↪ ι') (d : ι → Γ) (i : ι) :
    extendExponentByZero f d (f i) = d i :=
  f.injective.extend_apply d (0 : ι' → Γ) i

lemma extendExponentByZero_apply_of_not_mem (f : ι ↪ ι') (d : ι → Γ)
    (j : ι') (hj : j ∉ Set.range f) :
    extendExponentByZero f d j = 0 :=
  Function.extend_apply' (f := f) d (0 : ι' → Γ) j hj

variable [Fintype ι] [Fintype ι']

private lemma isNovikovSeries_restrictVariables [Zero A] (f : ι ↪ ι')
    (x : NovikovSeries Γ ι' A) :
    IsNovikovSeries (fun d => x (extendExponentByZero f d)) := by
  intro s hs C
  let s' : ι' → ℝ := Function.extend f s (fun _ => 1)
  have hs' : ∀ j, 0 < s' j := by
    intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      change 0 < Function.extend f s (fun _ => 1) (f i)
      rw [f.injective.extend_apply]
      exact hs i
    · simp [s', Function.extend_apply' s (fun _ => 1) j hj]
  refine ((x.isNovikovSeries s' hs' C).preimage_embedding (extendExponentByZero f)).subset ?_
  rintro d ⟨hd, hlt⟩
  refine ⟨hd, ?_⟩
  have hsum : (∑ i, s i * (d i : ℝ)) =
      ∑ j, s' j * (extendExponentByZero f d j : ℝ) := by
    apply Fintype.sum_of_injective f f.injective
    · intro j hj
      rw [extendExponentByZero_apply_of_not_mem f d j hj, ZeroMemClass.coe_zero,
        mul_zero]
    · intro i
      rw [extendExponentByZero_apply_image,
        show s' (f i) = s i from f.injective.extend_apply s (fun _ => 1) i]
  rw [← hsum]
  exact hlt

variable [AddMonoid A]

/-- Restrict a Novikov series along an embedding of variable sets by retaining
coefficients on the embedded coordinate subspace. -/
noncomputable def restrictVariables (f : ι ↪ ι') :
    NovikovSeries Γ ι' A →+ NovikovSeries Γ ι A where
  toFun x := ⟨fun d => x (extendExponentByZero f d), by exact isNovikovSeries_restrictVariables f x⟩
  map_zero' := by
    ext d
    rfl
  map_add' x y := by
    ext d
    rfl

@[simp]
lemma restrictVariables_apply (f : ι ↪ ι') (x : NovikovSeries Γ ι' A)
    (d : ι → Γ) :
    restrictVariables f x d = x (extendExponentByZero f d) := rfl

/-- The support of a variable restriction is the preimage of the original
support under zero-extension of exponent vectors. -/
lemma support_restrictVariables (f : ι ↪ ι') (x : NovikovSeries Γ ι' A) :
    (restrictVariables f x).support = (extendExponentByZero f) ⁻¹' x.support := rfl

lemma mem_support_restrictVariables (f : ι ↪ ι') (x : NovikovSeries Γ ι' A)
    (d : ι → Γ) :
    d ∈ (restrictVariables f x).support ↔ extendExponentByZero f d ∈ x.support :=
  Iff.rfl

/-- Variable restriction commutes with additive maps on coefficients. -/
lemma restrictVariables_map [AddMonoid B] (f : ι ↪ ι') (g : A →+ B)
    (x : NovikovSeries Γ ι' A) :
    restrictVariables f (map g x) = map g (restrictVariables f x) := rfl

end Restrict

section Substitute

variable [AddSubmonoidClass S ℝ] [Fintype ι] [Fintype ι']

/-- Restriction along an embedding is a left inverse to substitution along the
same embedding. -/
@[simp]
lemma restrictVariables_substitute [AddCommMonoid A] (f : ι ↪ ι') (x : NovikovSeries Γ ι A) :
    restrictVariables f (substitute f x) = x := by
  classical
  ext d
  rw [restrictVariables_apply, substitute_apply_of_injective f.injective]
  have hzero : ∀ j, (∀ i, f i ≠ j) → extendExponentByZero f d j = 0 := by
    intro j hj
    apply extendExponentByZero_apply_of_not_mem
    rintro ⟨i, hi⟩
    exact hj i hi
  rw [ite_eq_left hzero]
  exact congrArg (fun e => x e) (funext (extendExponentByZero_apply_image f d))

/-- Restricting and then substituting preserves the coefficients whose exponents vanish
outside the chosen variables. -/
lemma substitute_restrictVariables_apply [AddCommMonoid A] (f : ι ↪ ι')
    (y : NovikovSeries Γ ι' A) (b : ι' → Γ) (hb : ∀ j, (∀ i, f i ≠ j) → b j = 0) :
    substitute f (restrictVariables f y) b = y b := by
  classical
  rw [substitute_apply_of_injective f.injective, ite_eq_left hb, restrictVariables_apply]
  apply congrArg (fun e => y e)
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    exact extendExponentByZero_apply_image f _ i
  · exact (extendExponentByZero_apply_of_not_mem f _ j hj).trans
      (hb j fun i hi => hj ⟨i, hi⟩).symm

/-- Restriction is linear over the smaller series ring acting by substitution.
In a contributing pair, the first exponent and the sum both vanish off the image of `f`,
so the second exponent does too. -/
lemma restrictVariables_substitute_mul [Semiring A] (f : ι ↪ ι') (x : NovikovSeries Γ ι A)
    (y : NovikovSeries Γ ι' A) :
    restrictVariables f (substitute f x * y) = x * restrictVariables f y := by
  classical
  conv_rhs => rw [← restrictVariables_substitute f (x * restrictVariables f y), substitute_mul]
  ext d
  rw [restrictVariables_apply, restrictVariables_apply, NovikovSeries.coeff_mul,
    NovikovSeries.coeff_mul, NovikovSeries.convolutionCoeff, NovikovSeries.convolutionCoeff]
  have hy (a b : ι' → Γ) (he : a + b = extendExponentByZero f d) (ha : substitute f x a ≠ 0) :
      substitute f (restrictVariables f y) b = y b := by
    rw [substitute_apply_of_injective f.injective] at ha
    have hb (j : ι') (hj : ∀ i, f i ≠ j) : b j = 0 := by
      have hz : ∀ k, (∀ i, f i ≠ k) → a k = 0 := of_not_not fun h => ha (ite_eq_right h)
      have h := congrFun he j
      rw [Pi.add_apply, hz j hj, zero_add, extendExponentByZero_apply_of_not_mem] at h
      · exact h
      · exact fun ⟨i, hi⟩ => hj i hi
    exact substitute_restrictVariables_apply f y b hb
  apply Finset.sum_congr
  · ext ⟨a, b⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact and_congr_right fun he => and_congr_right fun ha => by rw [hy a b he ha]
  · rintro ⟨a, b⟩ hp
    obtain ⟨he, ha, -⟩ := (Set.Finite.mem_toFinset _).mp hp
    exact congrArg (substitute f x a * ·) (hy a b he ha).symm

/-- Substitution along an injective variable map is injective. -/
theorem substitute_injective [AddCommMonoid A] (f : ι → ι') (hf : Function.Injective f) :
    Function.Injective (substitute (Γ := Γ) (A := A) f) := by
  let e : ι ↪ ι' := ⟨f, hf⟩
  have hleft :
      Function.LeftInverse (restrictVariables (Γ := Γ) (A := A) e)
        (substitute (Γ := Γ) (A := A) e) :=
    restrictVariables_substitute (Γ := Γ) e
  exact hleft.injective

/-- The ring homomorphism induced by an injective variable map is injective. -/
theorem substituteRingHom_injective [Semiring A] (f : ι → ι')
    (hf : Function.Injective f) :
    Function.Injective (substituteRingHom (Γ := Γ) (A := A) f) :=
  substitute_injective f hf

end Substitute

section FinTwo

variable [ZeroMemClass S ℝ] [AddMonoid A]

private def fin2FirstAxis : Unit ↪ Fin 2 where
  toFun _ := 0
  inj' _ _ _ := Subsingleton.elim _ _

private def fin2SecondAxis : Unit ↪ Fin 2 where
  toFun _ := 1
  inj' _ _ _ := Subsingleton.elim _ _

/-- Restriction of a two-variable Novikov series to its first coordinate axis. -/
@[no_expose]
noncomputable def restrictFirstAxis :
    NovikovSeries Γ (Fin 2) A →+ NovikovSeries Γ Unit A :=
  restrictVariables fin2FirstAxis

/-- Restriction of a two-variable Novikov series to its second coordinate axis. -/
@[no_expose]
noncomputable def restrictSecondAxis :
    NovikovSeries Γ (Fin 2) A →+ NovikovSeries Γ Unit A :=
  restrictVariables fin2SecondAxis

@[simp]
lemma restrictFirstAxis_apply (x : NovikovSeries Γ (Fin 2) A) (d : Unit → Γ) :
    restrictFirstAxis x d = x (fun i : Fin 2 => if i = 0 then d () else 0) := by
  rw [restrictFirstAxis, restrictVariables_apply]
  apply congrArg (fun e => x e)
  funext i
  fin_cases i
  · exact extendExponentByZero_apply_image fin2FirstAxis d ()
  · rw [extendExponentByZero_apply_of_not_mem]
    · rfl
    · rintro ⟨u, hu⟩
      exact (show (0 : Fin 2) ≠ 1 by decide) hu

@[simp]
lemma restrictSecondAxis_apply (x : NovikovSeries Γ (Fin 2) A) (d : Unit → Γ) :
    restrictSecondAxis x d = x (fun i : Fin 2 => if i = 0 then 0 else d ()) := by
  rw [restrictSecondAxis, restrictVariables_apply]
  apply congrArg (fun e => x e)
  funext i
  fin_cases i
  · rw [extendExponentByZero_apply_of_not_mem]
    · rfl
    · rintro ⟨u, hu⟩
      exact (show (1 : Fin 2) ≠ 0 by decide) hu
  · exact extendExponentByZero_apply_image fin2SecondAxis d ()

lemma restrictFirstAxis_map [AddMonoid B] (g : A →+ B)
    (x : NovikovSeries Γ (Fin 2) A) :
    restrictFirstAxis (map g x) = map g (restrictFirstAxis x) := by
  simpa [restrictFirstAxis] using restrictVariables_map fin2FirstAxis g x

lemma restrictSecondAxis_map [AddMonoid B] (g : A →+ B)
    (x : NovikovSeries Γ (Fin 2) A) :
    restrictSecondAxis (map g x) = map g (restrictSecondAxis x) := by
  simpa [restrictSecondAxis] using restrictVariables_map fin2SecondAxis g x

end FinTwo

variable [AddSubmonoidClass S ℝ] [AddCommMonoid A]

@[simp]
lemma restrictFirstAxis_substitute (x : NovikovSeries Γ Unit A) :
    restrictFirstAxis (substitute (fun _ : Unit => (0 : Fin 2)) x) = x := by
  change restrictVariables fin2FirstAxis (substitute fin2FirstAxis x) = x
  exact restrictVariables_substitute fin2FirstAxis x

@[simp]
lemma restrictSecondAxis_substitute (x : NovikovSeries Γ Unit A) :
    restrictSecondAxis (substitute (fun _ : Unit => (1 : Fin 2)) x) = x := by
  change restrictVariables fin2SecondAxis (substitute fin2SecondAxis x) = x
  exact restrictVariables_substitute fin2SecondAxis x

@[simp]
lemma restrictSecondAxis_substitute_mul {R : Type*} [Semiring R] (x : NovikovSeries Γ Unit R)
    (y : NovikovSeries Γ (Fin 2) R) :
    restrictSecondAxis (substitute (fun _ : Unit => (1 : Fin 2)) x * y) =
      x * restrictSecondAxis y :=
  restrictVariables_substitute_mul fin2SecondAxis x y

end Novikov
