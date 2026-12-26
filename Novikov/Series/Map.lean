module

public import Novikov.Series.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Support

/-!
# Coefficientwise maps of Novikov series

The additive map `Novikov.map` and its linear version `Novikov.lmap` preserve injections
and surjections. A series is in the image precisely when each of its coefficients is.
For exactness see `Novikov.Series.Exact`.
-/

@[expose] public section

namespace Novikov

variable {ι : Type*} [Fintype ι] {S : Type*} [SetLike S ℝ] {Γ : S}

section AddMonoid

variable {A B C : Type*} [AddMonoid A] [AddMonoid B] [AddMonoid C]

/-- Postcomposition with an additive homomorphism preserves Novikov finiteness. -/
lemma IsNovikovSeries.comp {f : A →+ B} {g : (ι → Γ) → A} (hg : IsNovikovSeries g) :
    IsNovikovSeries (f ∘ g) :=
  hg.subset (Function.support_comp_subset (map_zero f) g)

/-- Apply an additive homomorphism to every coefficient. -/
def map (f : A →+ B) : NovikovSeries Γ ι A →+ NovikovSeries Γ ι B where
  toFun s := ⟨f ∘ s.coeff, s.isNovikovSeries.comp⟩
  map_zero' := NovikovSeries.ext fun _ => map_zero f
  map_add' _ _ := NovikovSeries.ext fun _ => map_add f _ _

@[simp]
lemma map_apply (f : A →+ B) (s : NovikovSeries Γ ι A) (d : ι → Γ) :
    map f s d = f (s d) := rfl

lemma support_map_subset (f : A →+ B) (s : NovikovSeries Γ ι A) :
    (map f s).support ⊆ s.support :=
  Function.support_comp_subset (map_zero f) s.coeff

lemma support_map_of_injective (f : A →+ B) (hf : Function.Injective f)
    (s : NovikovSeries Γ ι A) : (map f s).support = s.support :=
  Function.support_comp_eq f (map_eq_zero_iff f hf) s.coeff

@[simp]
lemma map_monomial (f : A →+ B) (a : A) (d : ι → Γ) :
    map f (NovikovSeries.monomial a d) = NovikovSeries.monomial (f a) d := by
  ext e
  simp [apply_ite f]

lemma map_id : map (Γ := Γ) (ι := ι) (AddMonoidHom.id A) =
    AddMonoidHom.id (NovikovSeries Γ ι A) := rfl

lemma map_comp (f : A →+ B) (g : B →+ C) :
    map (Γ := Γ) (ι := ι) (g.comp f) = (map g).comp (map f) := rfl

theorem map_injective (f : A →+ B) (hf : Function.Injective f) :
    Function.Injective (map (Γ := Γ) (ι := ι) f) :=
  fun _ _ h => NovikovSeries.ext fun d => hf (DFunLike.congr_fun h d)

/-- Lift coefficients in the range of `f` without enlarging the support. -/
lemma exists_map_eq_and_support_subset (f : A →+ B) (s : NovikovSeries Γ ι B)
    (h : ∀ d, s d ∈ Set.range f) :
    ∃ t, map f t = s ∧ t.support ⊆ s.support := by
  classical
  let g := fun d => if s d = 0 then 0 else (h d).choose
  have hg : Function.support g ⊆ s.support := fun _ hd hzero => hd (ite_eq_left hzero)
  refine ⟨⟨g, s.isNovikovSeries.subset hg⟩, NovikovSeries.ext fun d => ?_, hg⟩
  change f (g d) = s d
  by_cases hd : s d = 0
  · simp [g, hd]
  · simpa only [g, ite_eq_right hd] using (h d).choose_spec

lemma mem_range_map_iff (f : A →+ B) (s : NovikovSeries Γ ι B) :
    s ∈ Set.range (map f) ↔ ∀ d, s d ∈ Set.range f := by
  constructor
  · rintro ⟨t, rfl⟩ d
    exact ⟨t d, rfl⟩
  · intro h
    obtain ⟨t, ht, -⟩ := exists_map_eq_and_support_subset f s h
    exact ⟨t, ht⟩

theorem map_surjective (f : A →+ B) (hf : Function.Surjective f) :
    Function.Surjective (map (Γ := Γ) (ι := ι) f) :=
  fun s => (mem_range_map_iff f s).mpr fun d => hf (s d)

end AddMonoid

section Linear

variable {R M N P : Type*} [Semiring R]
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
variable [Module R M] [Module R N] [Module R P]

/-- Apply a linear map to every coefficient. -/
def lmap (f : M →ₗ[R] N) : NovikovSeries Γ ι M →ₗ[R] NovikovSeries Γ ι N where
  toFun := map f.toAddMonoidHom
  map_add' := (map (Γ := Γ) (ι := ι) f.toAddMonoidHom).map_add
  map_smul' _ _ := NovikovSeries.ext fun _ => map_smul f _ _

@[simp]
lemma lmap_apply (f : M →ₗ[R] N) (s : NovikovSeries Γ ι M) (d : ι → Γ) :
    lmap f s d = f (s d) := rfl

@[simp]
lemma lmap_toAddMonoidHom (f : M →ₗ[R] N) :
    (lmap (Γ := Γ) (ι := ι) f).toAddMonoidHom = map f.toAddMonoidHom := rfl

lemma lmap_id : lmap (Γ := Γ) (ι := ι) (LinearMap.id (R := R) (M := M)) = LinearMap.id := rfl

lemma lmap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    lmap (Γ := Γ) (ι := ι) (g.comp f) = (lmap g).comp (lmap f) := rfl

theorem lmap_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (lmap (Γ := Γ) (ι := ι) f) :=
  map_injective f.toAddMonoidHom hf

theorem lmap_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (lmap (Γ := Γ) (ι := ι) f) :=
  map_surjective f.toAddMonoidHom hf

end Linear

end Novikov
