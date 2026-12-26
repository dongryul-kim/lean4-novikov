module

public import Novikov.Series.Basic -- shake: keep (coefficients and extensionality)
public import Novikov.Series.Map
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Exactness of coefficientwise maps

Taking Novikov series preserves exactness, since a series lifts through a coefficient map
if and only if each coefficient does. See `Novikov.Series.Functor` for the categorical form.
-/

@[expose] public section

namespace Novikov

variable {ι : Type*} [Fintype ι] {S : Type*} [SetLike S ℝ] {Γ : S}

/-- Coefficientwise maps of additive groups preserve exactness. -/
theorem map_exact {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) :
    (map (Γ := Γ) (ι := ι) f).range = (map (Γ := Γ) (ι := ι) g).ker := by
  ext s
  change s ∈ Set.range (map f) ↔ map g s = 0
  rw [mem_range_map_iff, NovikovSeries.ext_iff]
  change (∀ d, s d ∈ f.range) ↔ ∀ d, g (s d) = 0
  rw [h]
  rfl

/-- Coefficientwise linear maps preserve exactness. -/
theorem lmap_exact {R M N P : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Function.Exact (lmap (Γ := Γ) (ι := ι) f) (lmap (Γ := Γ) (ι := ι) g) := by
  change Function.Exact (map (Γ := Γ) (ι := ι) f.toAddMonoidHom) (map g.toAddMonoidHom)
  rw [AddMonoidHom.exact_iff, eq_comm]
  exact map_exact _ _ (AddMonoidHom.exact_iff.mp
    (show Function.Exact f.toAddMonoidHom g.toAddMonoidHom from h)).symm

end Novikov
