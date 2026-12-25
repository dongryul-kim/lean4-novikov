module

public import Novikov.Series.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Exactness of the Novikov series functor

We show that the functor $A \mapsto \text{NovikovSeries } \Gamma \ \iota \ A$ is exact.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

variable {ι A B C : Type*} [Fintype ι]
variable {S : Type*} [SetLike S ℝ] {Γ : S}

universe uι uA

section AddMonoid

variable [AddMonoid A] [AddMonoid B] [AddMonoid C]

/-- Postcomposition with an additive homomorphism preserves Novikov finiteness. -/
lemma IsNovikovSeries.comp {f : A →+ B} {g : (ι → Γ) → A} (hg : IsNovikovSeries g) :
    IsNovikovSeries (f ∘ g) :=
  hg.subset (Function.support_comp_subset (map_zero f) g)

/-- The map on Novikov series induced by an additive homomorphism. -/
def map (f : A →+ B) : NovikovSeries Γ ι A →+ NovikovSeries Γ ι B where
  toFun s := ⟨f ∘ s.coeff, s.isNovikovSeries.comp⟩
  map_zero' := by
    ext d
    simp
  map_add' s t := by
    ext d
    simp

@[simp]
lemma map_apply (f : A →+ B) (s : NovikovSeries Γ ι A) (d : ι → Γ) :
    (map f s).coeff d = f (s.coeff d) :=
  rfl

/-- `map` preserves the identity map. -/
theorem map_id : map (Γ := Γ) (ι := ι) (AddMonoidHom.id A) =
    AddMonoidHom.id (NovikovSeries Γ ι A) := by
  ext s d
  rfl

/-- `map` is functorial with respect to composition. -/
theorem map_comp (f : A →+ B) (g : B →+ C) :
    map (Γ := Γ) (ι := ι) (g.comp f) = (map g).comp (map f) := by
  ext s d
  rfl

/-- Novikov series with fixed exponent and variable sets, functorial in the
additive coefficient group. -/
def novikovSeriesFunctor (Γ : S) (ι : Type uι) [Fintype ι] :
    AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι} where
  obj A := AddCommGrpCat.of (NovikovSeries Γ ι A)
  map f := AddCommGrpCat.ofHom (map (Γ := Γ) (ι := ι) f.hom)
  map_id A := by
    apply AddCommGrpCat.hom_ext
    simpa using (Novikov.map_id (Γ := Γ) (ι := ι) (A := A))
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    simpa using (Novikov.map_comp (Γ := Γ) (ι := ι) f.hom g.hom)

instance novikovSeriesFunctorAdditive (Γ : S) (ι : Type uι) [Fintype ι] :
    (novikovSeriesFunctor Γ ι :
      AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}).Additive where
  map_add := by
    intro A B f g
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    apply NovikovSeries.ext
    intro d
    rfl

@[simp]
lemma novikovSeriesFunctor_obj_coe (Γ : S) (ι : Type uι) [Fintype ι]
    (A : AddCommGrpCat.{uA}) :
    ((novikovSeriesFunctor Γ ι).obj A : Type (max uA uι)) =
      NovikovSeries Γ ι A := rfl

@[simp]
lemma novikovSeriesFunctor_map_hom (Γ : S) (ι : Type uι) [Fintype ι]
    {A B : AddCommGrpCat.{uA}} (f : A ⟶ B) :
    ((novikovSeriesFunctor Γ ι).map f).hom =
      map (Γ := Γ) (ι := ι) f.hom := rfl

/-- If every value of a Novikov series `s` lies in the range of `f : A →+ B`,
then there is a function `g` such that `f ∘ g = s.coeff` and `g` vanishes where `s` does.
Used to lift preimages in `map_surjective` and `map_exact_backward`. -/
lemma exists_preimage_of_range {f : A →+ B} (s : NovikovSeries Γ ι B)
    (h_range : ∀ d, s d ∈ Set.range f) :
    ∃ g : (ι → Γ) → A, (∀ d, f (g d) = s d) ∧ (∀ d, g d ≠ 0 → s d ≠ 0) := by
  classical
  let g := fun d => if s.coeff d = 0 then 0 else Classical.choose (h_range d)
  refine ⟨g, ?_, ?_⟩
  · intro d
    dsimp [g]
    split_ifs with h
    · rw [h, f.map_zero]
    · exact Classical.choose_spec (h_range d)
  · intro d hg
    dsimp [g] at hg
    split_ifs at hg with h
    · exact (hg rfl).elim
    · exact h

/-- The map on Novikov series preserves injectivity. -/
theorem map_injective (f : A →+ B) (hf : Function.Injective f) :
    Function.Injective (map (Γ := Γ) (ι := ι) f) := by
  intro s t h
  ext d
  apply hf
  rw [← map_apply f s d, h, map_apply]

/-- The map on Novikov series preserves surjectivity. -/
theorem map_surjective (f : A →+ B) (hf : Function.Surjective f) :
    Function.Surjective (map (Γ := Γ) (ι := ι) f) := by
  intro s
  obtain ⟨g, hg, hs⟩ := exists_preimage_of_range (f := f) s fun d => hf (s d)
  exact ⟨⟨g, s.isNovikovSeries.of_support_subset hs⟩, NovikovSeries.ext hg⟩

end AddMonoid

variable [AddGroup A] [AddGroup B] [AddGroup C]

lemma map_exact_forward (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) :
    (map (Γ := Γ) (ι := ι) f).range ≤ (map (Γ := Γ) (ι := ι) g).ker := by
  rintro s ⟨t, rfl⟩
  ext d
  simp only [map_apply, NovikovSeries.coeff_zero]
  have h_comp : g.comp f = 0 := by
    ext x
    have : f x ∈ f.range := ⟨x, rfl⟩
    rw [h] at this
    exact this
  rw [← AddMonoidHom.comp_apply, h_comp]
  rfl

lemma map_exact_backward (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) :
    (map (Γ := Γ) (ι := ι) g).ker ≤ (map (Γ := Γ) (ι := ι) f).range := by
  intro s hs
  have h_range : ∀ d, s.coeff d ∈ f.range := by
    intro d
    rw [h]
    change g (s.coeff d) = 0
    have h_val : ((map g) s).coeff d = 0 := by
      rw [(AddMonoidHom.mem_ker).mp hs]
      rfl
    exact h_val
  obtain ⟨t, ht, hs⟩ := exists_preimage_of_range (f := f) s h_range
  exact ⟨⟨t, s.isNovikovSeries.of_support_subset hs⟩, NovikovSeries.ext ht⟩

/-- The functor `NovikovSeries` preserves exactness. -/
theorem map_exact (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) :
    (map (Γ := Γ) (ι := ι) f).range = (map (Γ := Γ) (ι := ι) g).ker :=
  le_antisymm (map_exact_forward f g h) (map_exact_backward f g h)

/-- The bundled Novikov-series functor maps exact short complexes of additive
commutative groups to exact short complexes. -/
theorem novikovSeriesFunctor_map_exact (Γ : S) (ι : Type uι) [Fintype ι]
    (K : ShortComplex AddCommGrpCat.{uA}) (hK : K.Exact) :
    (K.map (novikovSeriesFunctor Γ ι)).Exact := by
  rw [ShortComplex.ab_exact_iff_range_eq_ker] at hK ⊢
  exact map_exact K.f.hom K.g.hom hK

noncomputable instance novikovSeriesFunctorPreservesHomology
    (Γ : S) (ι : Type uι) [Fintype ι] :
    (novikovSeriesFunctor Γ ι :
      AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _
    (novikovSeriesFunctor_map_exact Γ ι)

noncomputable instance novikovSeriesFunctorPreservesFiniteLimits
    (Γ : S) (ι : Type uι) [Fintype ι] :
    Limits.PreservesFiniteLimits
      (novikovSeriesFunctor Γ ι :
        AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}) :=
  (novikovSeriesFunctor Γ ι).preservesFiniteLimits_of_preservesHomology

noncomputable instance novikovSeriesFunctorPreservesFiniteColimits
    (Γ : S) (ι : Type uι) [Fintype ι] :
    Limits.PreservesFiniteColimits
      (novikovSeriesFunctor Γ ι :
        AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}) :=
  (novikovSeriesFunctor Γ ι).preservesFiniteColimits_of_preservesHomology

section Linear

variable {R M N P : Type*} [Semiring R]

section AddCommMonoid

variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
variable [Module R M] [Module R N] [Module R P]

/-- `R`-linear induced map on Novikov series from an `R`-linear map,
obtained by equipping the coefficientwise additive-functor map with its scalar
compatibility. -/
def lmap (f : M →ₗ[R] N) : NovikovSeries Γ ι M →ₗ[R] NovikovSeries Γ ι N where
  toFun := map (Γ := Γ) (ι := ι) f.toAddMonoidHom
  map_add' := (map (Γ := Γ) (ι := ι) f.toAddMonoidHom).map_add
  map_smul' r s := by
    ext d
    change f (r • s.coeff d) = r • f (s.coeff d)
    rw [map_smul]

@[simp]
lemma lmap_apply (f : M →ₗ[R] N) (s : NovikovSeries Γ ι M) (d : ι → Γ) :
    (lmap (Γ := Γ) (ι := ι) f s).coeff d = f (s.coeff d) :=
  rfl

@[simp]
lemma lmap_toAddMonoidHom (f : M →ₗ[R] N) :
    (lmap (Γ := Γ) (ι := ι) f).toAddMonoidHom = map f.toAddMonoidHom := rfl

theorem lmap_id : lmap (Γ := Γ) (ι := ι) (LinearMap.id (R := R) (M := M)) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  exact DFunLike.congr_fun (map_id (Γ := Γ) (ι := ι) (A := M)) s

theorem lmap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    lmap (Γ := Γ) (ι := ι) (g.comp f) = (lmap g).comp (lmap f) := by
  apply LinearMap.ext
  intro s
  exact DFunLike.congr_fun
    (map_comp (Γ := Γ) (ι := ι) f.toAddMonoidHom g.toAddMonoidHom) s

theorem lmap_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (lmap (Γ := Γ) (ι := ι) f) :=
  map_injective f.toAddMonoidHom hf

theorem lmap_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (lmap (Γ := Γ) (ι := ι) f) :=
  map_surjective f.toAddMonoidHom hf

end AddCommMonoid

variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

/-- `lmap` preserves exactness. -/
theorem lmap_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Function.Exact (lmap (Γ := Γ) (ι := ι) f) (lmap (Γ := Γ) (ι := ι) g) := by
  have hker : f.toAddMonoidHom.range = g.toAddMonoidHom.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp only [LinearMap.toAddMonoidHom_coe, AddMonoidHom.mem_ker]
      have : g (f x) = 0 := h.apply_apply_eq_zero x
      exact this
    · intro hy
      simp only [LinearMap.toAddMonoidHom_coe, AddMonoidHom.mem_ker] at hy
      have : ∃ x, f x = y := (h y).mp hy
      obtain ⟨x, hx⟩ := this
      exact ⟨x, hx⟩
  have hrange := map_exact (Γ := Γ) (ι := ι) f.toAddMonoidHom g.toAddMonoidHom hker
  intro s
  constructor
  · intro hs
    have hs' : (map g.toAddMonoidHom) s = 0 := by
      ext d
      have : (lmap (Γ := Γ) (ι := ι) g s).coeff d = 0 := by rw [hs]; rfl
      simpa using this
    have : s ∈ (map (Γ := Γ) (ι := ι) f.toAddMonoidHom).range := by
      rw [hrange]
      exact (AddMonoidHom.mem_ker).mpr hs'
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by ext d; have := congrArg (·.coeff d) ht; simpa using this⟩
  · rintro ⟨t, rfl⟩
    ext d
    simp only [lmap_apply, NovikovSeries.coeff_zero]
    exact h.apply_apply_eq_zero (t.coeff d)

end Linear

end Novikov
