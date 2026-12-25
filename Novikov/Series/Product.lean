module

public import Novikov.Series.Substitute

/-! # Coefficientwise product maps for Novikov series

For a family of commutative rings `K : I → Type*`, a Novikov series over the
product ring `∀ i, K i` can be evaluated coefficientwise at each component `i`,
yielding a Novikov series over `K i`.  Bundling these evaluations gives an
injective ring homomorphism

```
NovikovSeries Γ ι (∀ i, K i) →+* (∀ i, NovikovSeries Γ ι (K i)).
```

This map is *not* an isomorphism in general: a family of Novikov series over the
individual `K i` need not satisfy a uniform Novikov finiteness condition.  The
injection is the basic tool for descent over a product of fields, where
`A((t))` is embedded into `∏ K_i((t))`.
-/

@[expose] public section

namespace Novikov

universe u v

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
variable {Γ : S} {ι : Type*} [Fintype ι]
variable {I : Type u} (K : I → Type v) [∀ i, CommRing (K i)]

/-- Coefficientwise evaluation: project a Novikov series over the product ring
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
product ring is determined by its component projections. -/
lemma coeffwisePiRingHom_injective :
    Function.Injective (coeffwisePiRingHom (Γ := Γ) (ι := ι) K) := by
  intro f g h
  ext d i
  simpa using congrArg (fun z => z i d) h

/-! ## Compatibility with substitution

The coefficientwise evaluation maps commute with substitution in the variable
set.  Since every cosimplicial face map of the Novikov cosimplicial ring is a
substitution `substituteRingHom φ`, this single lemma yields compatibility with
all face maps. -/

/-- Coefficientwise evaluation commutes with substitution.  Specialized to the
cosimplicial face maps, this expresses that the projection
`A((t)) → K_i((t))` is a map of cosimplicial rings. -/
lemma coeffwiseEvalRingHom_substituteRingHom {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (i : I) (φ : ι → ι') (f : NovikovSeries Γ ι (∀ j, K j)) :
    coeffwiseEvalRingHom K i (substituteRingHom φ f) =
      substituteRingHom φ (coeffwiseEvalRingHom K i f) :=
  mapRingHom_substitute (Pi.evalRingHom K i) φ f

end Novikov
