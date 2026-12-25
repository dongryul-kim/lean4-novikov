module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Substitute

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
variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

/-- Extend an exponent vector along an embedding of variable sets, assigning
zero to every omitted coordinate. -/
noncomputable def extendExponentByZero (f : ι ↪ ι') : (ι → Γ) ↪ (ι' → Γ) where
  toFun d := Function.extend f d 0
  inj' := Function.extend_injective f.injective (0 : ι' → Γ)

@[simp]
lemma extendExponentByZero_apply_image (f : ι ↪ ι') (d : ι → Γ) (i : ι) :
    extendExponentByZero f d (f i) = d i := by
  simpa [extendExponentByZero] using
    f.injective.extend_apply d (0 : ι' → Γ) i

lemma extendExponentByZero_apply_of_not_mem (f : ι ↪ ι') (d : ι → Γ)
    (j : ι') (hj : j ∉ Set.range f) :
    extendExponentByZero f d j = 0 := by
  simpa [extendExponentByZero] using
    Function.extend_apply' d (0 : ι' → Γ) j hj

section Restrict

variable [Fintype ι] [Fintype ι'] [AddCommGroup A]

private lemma isNovikovSeries_restrictVariables (f : ι ↪ ι')
    (x : NovikovSeries Γ ι' A) :
    IsNovikovSeries (fun d => x.coeff (extendExponentByZero f d)) := by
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
  have hfin := Set.Finite.preimage
    (fun _ _ _ _ h => (extendExponentByZero f).injective h)
    (x.isNovikovSeries s' hs' C)
  refine hfin.subset ?_
  intro d hd
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hd ⊢
  refine ⟨hd.1, ?_⟩
  have hsum : (∑ i, s i * (d i : ℝ)) =
      ∑ j, s' j * (extendExponentByZero f d j : ℝ) := by
    apply Fintype.sum_of_injective f f.injective
    · intro j hj
      rw [extendExponentByZero_apply_of_not_mem f d j hj, ZeroMemClass.coe_zero,
        mul_zero]
    · intro i
      calc
        s i * (d i : ℝ) = s' (f i) * (d i : ℝ) := by
          rw [show s' (f i) = s i from f.injective.extend_apply s (fun _ => 1) i]
        _ = s' (f i) * (extendExponentByZero f d (f i) : ℝ) := by
          rw [extendExponentByZero_apply_image]
  exact hsum ▸ hd.2

/-- Restrict a Novikov series along an embedding of variable sets by retaining
coefficients on the embedded coordinate subspace. -/
noncomputable def restrictVariables (f : ι ↪ ι') :
    NovikovSeries Γ ι' A →+ NovikovSeries Γ ι A where
  toFun x := ⟨fun d => x.coeff (extendExponentByZero f d),
    by exact isNovikovSeries_restrictVariables f x⟩
  map_zero' := by
    ext d
    rfl
  map_add' x y := by
    ext d
    rfl

@[simp]
lemma restrictVariables_apply (f : ι ↪ ι') (x : NovikovSeries Γ ι' A)
    (d : ι → Γ) :
    (restrictVariables f x).coeff d = x.coeff (extendExponentByZero f d) := rfl

/-- The support of a variable restriction is the preimage of the original
support under zero-extension of exponent vectors. -/
lemma restrictVariables_support (f : ι ↪ ι') (x : NovikovSeries Γ ι' A) :
    (restrictVariables f x).support = (extendExponentByZero f) ⁻¹' x.support := rfl

lemma restrictVariables_mem_support (f : ι ↪ ι') (x : NovikovSeries Γ ι' A)
    (d : ι → Γ) :
    d ∈ (restrictVariables f x).support ↔ extendExponentByZero f d ∈ x.support :=
  Iff.rfl

/-- Variable restriction commutes with additive maps on coefficients. -/
lemma restrictVariables_map [AddCommGroup B] (f : ι ↪ ι') (g : A →+ B)
    (x : NovikovSeries Γ ι' A) :
    restrictVariables f (map g x) = map g (restrictVariables f x) := by
  ext d
  rfl

/-- Restriction along an embedding is a left inverse to substitution along the
same embedding. -/
@[simp]
lemma restrictVariables_substitute (f : ι ↪ ι') (x : NovikovSeries Γ ι A) :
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
  apply congrArg x.coeff
  funext i
  exact extendExponentByZero_apply_image f d i

/-- Substitution along an injective variable map is injective. -/
theorem substitute_injective (f : ι → ι') (hf : Function.Injective f) :
    Function.Injective (substitute (Γ := Γ) (A := A) f) := by
  let e : ι ↪ ι' := ⟨f, hf⟩
  have hleft :
      Function.LeftInverse (restrictVariables (Γ := Γ) (A := A) e)
        (substitute (Γ := Γ) (A := A) e) :=
    restrictVariables_substitute (Γ := Γ) e
  simpa [e] using hleft.injective

end Restrict

section RestrictRing

variable [Fintype ι] [Fintype ι'] [CommRing A]

/-- The ring homomorphism induced by an injective variable map is injective. -/
theorem substituteRingHom_injective (f : ι → ι')
    (hf : Function.Injective f) :
    Function.Injective (substituteRingHom (Γ := Γ) (A := A) f) :=
  substitute_injective f hf

end RestrictRing

section FinTwo

variable [AddCommGroup A]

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
    (restrictFirstAxis x).coeff d =
      x.coeff (fun i : Fin 2 => if i = 0 then d () else 0) := by
  rw [restrictFirstAxis, restrictVariables_apply]
  apply congrArg x.coeff
  funext i
  fin_cases i
  · exact extendExponentByZero_apply_image fin2FirstAxis d ()
  · rw [extendExponentByZero_apply_of_not_mem]
    · rfl
    · rintro ⟨u, hu⟩
      exact (show (0 : Fin 2) ≠ 1 by decide) hu

@[simp]
lemma restrictSecondAxis_apply (x : NovikovSeries Γ (Fin 2) A) (d : Unit → Γ) :
    (restrictSecondAxis x).coeff d =
      x.coeff (fun i : Fin 2 => if i = 0 then 0 else d ()) := by
  rw [restrictSecondAxis, restrictVariables_apply]
  apply congrArg x.coeff
  funext i
  fin_cases i
  · rw [extendExponentByZero_apply_of_not_mem]
    · rfl
    · rintro ⟨u, hu⟩
      exact (show (1 : Fin 2) ≠ 0 by decide) hu
  · exact extendExponentByZero_apply_image fin2SecondAxis d ()

lemma restrictFirstAxis_map [AddCommGroup B] (g : A →+ B)
    (x : NovikovSeries Γ (Fin 2) A) :
    restrictFirstAxis (map g x) = map g (restrictFirstAxis x) := by
  simpa [restrictFirstAxis] using restrictVariables_map fin2FirstAxis g x

lemma restrictSecondAxis_map [AddCommGroup B] (g : A →+ B)
    (x : NovikovSeries Γ (Fin 2) A) :
    restrictSecondAxis (map g x) = map g (restrictSecondAxis x) := by
  simpa [restrictSecondAxis] using restrictVariables_map fin2SecondAxis g x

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

end FinTwo

end Novikov
