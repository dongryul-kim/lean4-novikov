module

public import Novikov.Series.Basic -- shake: keep (coefficients)
public import Novikov.Series.Finite -- shake: keep (uniform support bounds)
public import Novikov.Series.Ring -- shake: keep (coefficient ring maps)
public import Novikov.Series.Substitute
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Subsemiring.Basic

/-! # Coefficientwise product maps for Novikov series

For a family of semirings `K : I → Type*`, a Novikov series over the product
semiring `∀ i, K i` can be evaluated coefficientwise at each component `i`,
yielding a Novikov series over `K i`.  Bundling these evaluations gives an
injective ring homomorphism

```
NovikovSeries Γ ι (∀ i, K i) →+* (∀ i, NovikovSeries Γ ι (K i)).
```

This map is *not* an isomorphism in general: a family of Novikov series over the
individual `K i` need not satisfy a uniform Novikov finiteness condition.
`mem_range_coeffwisePiRingHom_iff` characterizes the image by this condition, and
`coeffwisePiRingEquiv` gives the equivalence for finite products. The injection
is the basic tool for descent over a product of fields, where
`A((t))` is embedded into `∏ K_i((t))`.
-/

@[expose] public section

namespace Novikov

universe u v

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
variable {Γ : S} {ι : Type*} [Fintype ι]
variable {I : Type u} (K : I → Type v)

section Semiring

variable [∀ i, Semiring (K i)]

/-- Coefficientwise evaluation: project a Novikov series over the product semiring
`∀ j, K j` at component `i`, applying `Pi.evalRingHom` to every coefficient. -/
noncomputable def coeffwiseEvalRingHom (i : I) :
    NovikovSeries Γ ι (∀ j, K j) →+* NovikovSeries Γ ι (K i) :=
  mapRingHom (Γ := Γ) (ι := ι) (Pi.evalRingHom K i)

/-- Coefficientwise evaluation at an exponent is evaluation of the original
coefficient at the chosen component. -/
@[simp]
lemma coeffwiseEvalRingHom_apply (i : I)
    (f : NovikovSeries Γ ι (∀ j, K j)) (d : ι → Γ) :
    coeffwiseEvalRingHom K i f d = f d i :=
  rfl

/-- Coefficientwise evaluation sends a constant series to the constant series of
its evaluated coefficient. -/
@[simp]
lemma coeffwiseEvalRingHom_algebraMapNovikov (i : I) (a : ∀ i, K i) :
    coeffwiseEvalRingHom (Γ := Γ) (ι := ι) K i
        (algebraMapNovikov (Γ := Γ) (ι := ι) a) =
      algebraMapNovikov (Γ := Γ) (ι := ι) (a i) := by
  simpa [coeffwiseEvalRingHom] using
    RingHom.congr_fun
      (mapRingHom_comp_algebraMapNovikov (Γ := Γ) (ι := ι) (Pi.evalRingHom K i)) a

/-- The bundled product of the coefficientwise evaluation maps,
`NovikovSeries Γ ι (∀ i, K i) →+* (∀ i, NovikovSeries Γ ι (K i))`. -/
noncomputable def coeffwisePiRingHom :
    NovikovSeries Γ ι (∀ i, K i) →+* (∀ i, NovikovSeries Γ ι (K i)) :=
  RingHom.pi fun i => coeffwiseEvalRingHom K i

/-- The bundled coefficientwise product map evaluates componentwise at every
exponent. -/
@[simp]
lemma coeffwisePiRingHom_apply (f : NovikovSeries Γ ι (∀ j, K j))
    (i : I) (d : ι → Γ) :
    (coeffwisePiRingHom K f i) d = f d i :=
  rfl

/-- The coefficientwise product map is injective: a Novikov series over the
product semiring is determined by its component projections. -/
lemma coeffwisePiRingHom_injective :
    Function.Injective (coeffwisePiRingHom (Γ := Γ) (ι := ι) K) := by
  intro f g h
  ext d i
  simpa using congrArg (fun z => z i d) h

/-- A family comes from a series over the product precisely when the union of all
its supports is Novikov-finite. -/
lemma mem_range_coeffwisePiRingHom_iff (x : ∀ i, NovikovSeries Γ ι (K i)) :
    x ∈ (coeffwisePiRingHom K).rangeS ↔ IsNovikovFinite (⋃ i, (x i).support) := by
  rw [RingHom.mem_rangeS]
  constructor
  · rintro ⟨y, rfl⟩
    refine y.isNovikovFinite_support.subset ?_
    intro d hd hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hd
    exact hi (congrFun hy i)
  · intro hx
    refine ⟨⟨fun d i => x i d, hx.subset ?_⟩, rfl⟩
    intro d hd
    by_contra h
    exact hd (funext fun i => not_ne_iff.mp fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩))

variable [Finite I]

/-- Series over a finite product of semirings form the product of the series semirings. -/
noncomputable def coeffwisePiRingEquiv :
    NovikovSeries Γ ι (∀ i, K i) ≃+* (∀ i, NovikovSeries Γ ι (K i)) :=
  { coeffwisePiRingHom K with
    invFun x := ⟨fun d i => x i d, IsNovikovSeries.of_apply fun i => (x i).isNovikovSeries⟩
    left_inv _ := rfl
    right_inv _ := rfl }

@[simp]
lemma coeffwisePiRingEquiv_toRingHom :
    (↑(coeffwisePiRingEquiv (Γ := Γ) (ι := ι) K) : NovikovSeries Γ ι (∀ i, K i) →+*
      (∀ i, NovikovSeries Γ ι (K i))) = coeffwisePiRingHom K := rfl

@[simp]
lemma coeffwisePiRingEquiv_apply (f : NovikovSeries Γ ι (∀ i, K i)) (i : I) (d : ι → Γ) :
    coeffwisePiRingEquiv K f i d = f d i := rfl

@[simp]
lemma coeffwisePiRingEquiv_symm_apply (x : ∀ i, NovikovSeries Γ ι (K i))
    (d : ι → Γ) (i : I) : (coeffwisePiRingEquiv K).symm x d i = x i d := rfl

end Semiring

/-! ## Compatibility with substitution

The coefficientwise evaluation maps commute with substitution in the variable
set.  Since every cosimplicial face map of the Novikov cosimplicial ring is a
substitution `substituteRingHom φ`, this single lemma yields compatibility with
all face maps. -/

variable [∀ i, Semiring (K i)]

/-- Coefficientwise evaluation commutes with substitution.  Specialized to the
cosimplicial face maps, this expresses that the projection
`A((t)) → K_i((t))` is a map of cosimplicial rings. -/
lemma coeffwiseEvalRingHom_substituteRingHom {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (i : I) (φ : ι → ι') (f : NovikovSeries Γ ι (∀ j, K j)) :
    coeffwiseEvalRingHom K i (substituteRingHom φ f) =
      substituteRingHom φ (coeffwiseEvalRingHom K i f) :=
  mapRingHom_substitute (Pi.evalRingHom K i) φ f

end Novikov
