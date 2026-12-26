module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Convolution -- shake: keep (convolution)
public import Novikov.Series.Map -- shake: keep (coefficientwise maps)
public import Novikov.Series.Module -- shake: keep (series action)
public import Novikov.Series.Ring -- shake: keep (series semiring)
public import Novikov.Series.Substitute
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Notation.Support
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Inclusion
import Mathlib.Logic.Function.Basic

/-!
# Extension of Novikov exponents

For an inclusion `h : (Γ : Set ℝ) ⊆ Δ`, `extendExponents h` extends coefficients by zero
and `restrictExponents h` restricts them back to `Γ`. The exponent sets may be of different
types: for example, `exponentsToReal Γ` includes a submonoid into the full real group.

Extension commutes with coefficient maps, substitution of variables and convolution.
Restriction is additive, but need not be multiplicative.
-/

@[expose] public section

namespace Novikov

variable {S T U : Type*} [SetLike S ℝ] [SetLike T ℝ] [SetLike U ℝ]
variable {Γ : S} {Δ : T} {Ω : U} (h : (Γ : Set ℝ) ⊆ Δ)
variable {ι M : Type*}

/-- The inclusion used to extend a series to arbitrary real exponents. -/
lemma exponentsToReal (Γ : S) : (Γ : Set ℝ) ⊆ (⊤ : AddSubgroup ℝ) :=
  fun _ _ => AddSubgroup.mem_top _

/-- Every coordinate of every supported exponent belongs to `Γ`. -/
def HasExponentSupport (Γ : S) [Fintype ι] [Zero M] (x : NovikovSeries Δ ι M) : Prop :=
  ∀ d, x d ≠ 0 → ∀ i, (d i : ℝ) ∈ Γ

variable [AddSubmonoidClass S ℝ] [AddSubmonoidClass T ℝ]

/-- The coordinatewise inclusion of exponent vectors as an additive homomorphism. -/
def includeExponent : (ι → Γ) →+ (ι → Δ) :=
  ((AddSubmonoidClass.subtype Γ).codRestrict Δ fun x => h x.property).compLeft ι

lemma includeExponent_injective : Function.Injective (includeExponent (ι := ι) h) :=
  (Set.inclusion_injective h).comp_left

lemma mem_range_includeExponent_iff (d : ι → Δ) :
    d ∈ Set.range (includeExponent h) ↔ ∀ i, (d i : ℝ) ∈ Γ := by
  constructor
  · rintro ⟨e, rfl⟩ i
    exact (e i).property
  · intro hd
    exact ⟨fun i => ⟨(d i : ℝ), hd i⟩, rfl⟩

variable [Fintype ι]

lemma includeExponent_pushExponents {ι' : Type*} (φ : ι → ι') (d : ι → Γ) :
    includeExponent h (pushExponents φ d) = pushExponents φ (includeExponent h d) := by
  funext i
  simp only [pushExponents, includeExponent, AddMonoidHom.compLeft_apply, Function.comp_apply,
    map_sum]

section Zero

variable [Zero M]

/-- Extend a `Γ`-exponent Novikov series by zero outside `Γ`. -/
noncomputable def extendExponents (x : NovikovSeries Γ ι M) : NovikovSeries Δ ι M where
  coeff := Function.extend (includeExponent h) x.coeff 0
  isNovikovFinite_support := by
    rw [Function.support_extend_zero (includeExponent_injective h)]
    intro w hw C
    refine ((x.isNovikovSeries w hw C).image (includeExponent h)).subset ?_
    rintro _ ⟨⟨d, hd, rfl⟩, hlt⟩
    exact ⟨d, ⟨hd, hlt⟩, rfl⟩

lemma support_extendExponents (x : NovikovSeries Γ ι M) :
    (extendExponents h x).support = includeExponent h '' x.support :=
  Function.support_extend_zero (g := x.coeff) (includeExponent_injective h)

@[simp]
lemma extendExponents_apply_include (x : NovikovSeries Γ ι M) (d : ι → Γ) :
    extendExponents h x (includeExponent h d) = x d :=
  (includeExponent_injective h).extend_apply x.coeff 0 d

lemma extendExponents_apply_of_not_mem (x : NovikovSeries Γ ι M) (d : ι → Δ)
    (hd : ¬ ∀ i, (d i : ℝ) ∈ Γ) : extendExponents h x d = 0 :=
  Function.extend_apply' (f := includeExponent h) x.coeff 0 d
    (mt (mem_range_includeExponent_iff h d).mp hd)

lemma hasExponentSupport_extendExponents (x : NovikovSeries Γ ι M) :
    HasExponentSupport Γ (extendExponents h x) :=
  fun d hd => of_not_not fun hn => hd (extendExponents_apply_of_not_mem h x d hn)

/-- Restrict coefficients to exponent vectors in `Γ`. -/
def restrictExponents (x : NovikovSeries Δ ι M) : NovikovSeries Γ ι M where
  coeff := fun d => x (includeExponent h d)
  isNovikovFinite_support w hw C :=
    (x.isNovikovSeries w hw C).preimage (includeExponent_injective h).injOn

lemma support_restrictExponents (x : NovikovSeries Δ ι M) :
    (restrictExponents h x).support = includeExponent h ⁻¹' x.support := rfl

@[simp]
lemma restrictExponents_apply (x : NovikovSeries Δ ι M) (d : ι → Γ) :
    restrictExponents h x d = x (includeExponent h d) := rfl

@[simp]
lemma restrictExponents_extendExponents (x : NovikovSeries Γ ι M) :
    restrictExponents h (extendExponents h x) = x :=
  NovikovSeries.ext (extendExponents_apply_include h x)

lemma extendExponents_injective :
    Function.Injective (extendExponents h : NovikovSeries Γ ι M → NovikovSeries Δ ι M) :=
  Function.LeftInverse.injective (g := restrictExponents h) (restrictExponents_extendExponents h)

lemma extendExponents_restrictExponents (x : NovikovSeries Δ ι M) (hx : HasExponentSupport Γ x) :
    extendExponents h (restrictExponents h x) = x := by
  ext d
  by_cases hd : ∀ i, (d i : ℝ) ∈ Γ
  · obtain ⟨e, rfl⟩ := (mem_range_includeExponent_iff h d).mpr hd
    exact extendExponents_apply_include h (restrictExponents h x) e
  · rw [extendExponents_apply_of_not_mem h _ d hd]
    exact (not_ne_iff.mp (mt (hx d) hd)).symm

lemma mem_range_extendExponents_iff (x : NovikovSeries Δ ι M) :
    x ∈ Set.range (extendExponents h) ↔ HasExponentSupport Γ x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact hasExponentSupport_extendExponents h y
  · exact fun hx => ⟨restrictExponents h x, extendExponents_restrictExponents h x hx⟩

/-- Identify an extension by checking its coefficients on `Γ` and its support. -/
lemma extendExponents_eq {x : NovikovSeries Γ ι M} {y : NovikovSeries Δ ι M}
    (hcoeff : ∀ d, x d = y (includeExponent h d)) (hy : HasExponentSupport Γ y) :
    extendExponents h x = y := by
  have he : x = restrictExponents h y := NovikovSeries.ext hcoeff
  rw [he, extendExponents_restrictExponents h y hy]

@[simp]
lemma restrictExponents_zero : restrictExponents h (0 : NovikovSeries Δ ι M) = 0 := rfl

@[simp]
lemma extendExponents_zero : extendExponents h (0 : NovikovSeries Γ ι M) = 0 :=
  NovikovSeries.coeff_injective (Function.extend_zero (includeExponent h))

@[simp]
lemma extendExponents_monomial (a : M) (d : ι → Γ) :
    extendExponents h (NovikovSeries.monomial a d) =
      NovikovSeries.monomial a (includeExponent h d) := by
  refine extendExponents_eq h (fun e => ?_) (fun e he => ?_)
  · simp only [NovikovSeries.coeff_monomial, (includeExponent_injective h).eq_iff]
  · exact (mem_range_includeExponent_iff h e).mp
      ⟨d, (show e = includeExponent h d from NovikovSeries.support_monomial_subset _ _ he).symm⟩

@[simp]
lemma extendExponents_one [One M] : extendExponents h (1 : NovikovSeries Γ ι M) = 1 := by
  rw [NovikovSeries.one_def, extendExponents_monomial, map_zero, NovikovSeries.one_def]

@[simp]
lemma extendExponents_refl (x : NovikovSeries Γ ι M) :
    extendExponents (Δ := Γ) Set.Subset.rfl x = x :=
  NovikovSeries.coeff_injective (Function.extend_id x.coeff 0)

@[simp]
lemma restrictExponents_refl (x : NovikovSeries Γ ι M) :
    restrictExponents (Γ := Γ) Set.Subset.rfl x = x := rfl

variable [AddSubmonoidClass U ℝ] (k : (Δ : Set ℝ) ⊆ Ω)

lemma extendExponents_trans (x : NovikovSeries Γ ι M) :
    extendExponents (h.trans k) x = extendExponents k (extendExponents h x) :=
  NovikovSeries.coeff_injective
    ((includeExponent_injective h).extend_comp (includeExponent_injective k) x.coeff 0)

lemma restrictExponents_trans (x : NovikovSeries Ω ι M) :
    restrictExponents (h.trans k) x = restrictExponents h (restrictExponents k x) := rfl

end Zero

section AddMonoid

variable [AddMonoid M]

lemma restrictExponents_add (x y : NovikovSeries Δ ι M) :
    restrictExponents h (x + y) = restrictExponents h x + restrictExponents h y := rfl

/-- Restriction of exponents as an additive homomorphism. -/
def restrictExponentsAddHom : NovikovSeries Δ ι M →+ NovikovSeries Γ ι M where
  toFun := restrictExponents h
  map_zero' := restrictExponents_zero h
  map_add' := restrictExponents_add h

@[simp]
lemma restrictExponentsAddHom_apply (x : NovikovSeries Δ ι M) :
    restrictExponentsAddHom h x = restrictExponents h x := rfl

lemma extendExponents_add (x y : NovikovSeries Γ ι M) :
    extendExponents h (x + y) = extendExponents h x + extendExponents h y := by
  have he := Function.extend_add (includeExponent h) x.coeff y.coeff 0 0
  rw [add_zero] at he
  exact NovikovSeries.coeff_injective he

/-- Extension by zero as an additive homomorphism. -/
noncomputable def extendExponentsAddHom : NovikovSeries Γ ι M →+ NovikovSeries Δ ι M where
  toFun := extendExponents h
  map_zero' := extendExponents_zero h
  map_add' := extendExponents_add h

@[simp]
lemma extendExponentsAddHom_apply (x : NovikovSeries Γ ι M) :
    extendExponentsAddHom h x = extendExponents h x := rfl

variable {N : Type*} [AddMonoid N]

lemma map_restrictExponents (g : M →+ N) (x : NovikovSeries Δ ι M) :
    map g (restrictExponents h x) = restrictExponents h (map g x) := rfl

lemma map_extendExponents (g : M →+ N) (x : NovikovSeries Γ ι M) :
    map g (extendExponents h x) = extendExponents h (map g x) := by
  symm
  refine extendExponents_eq h (fun d => ?_) (fun d hd => ?_)
  · rw [map_apply, map_apply, extendExponents_apply_include]
  · exact hasExponentSupport_extendExponents h x d (support_map_subset g _ hd)

end AddMonoid

/-- Extension by zero commutes with substitution, even when several variables are identified. -/
lemma extendExponents_substitute {ι' : Type*} [Fintype ι'] [AddCommMonoid M]
    (φ : ι → ι') (x : NovikovSeries Γ ι M) :
    extendExponents h (substitute φ x) = substitute φ (extendExponents h x) := by
  refine extendExponents_eq h (fun d => ?_) (fun d hd => ?_)
  · rw [substitute_apply, substitute_apply]
    refine Finset.sum_nbij (includeExponent h) ?_ (includeExponent_injective h).injOn ?_ ?_
    · intro e he
      obtain ⟨heq, hn⟩ := mem_finite_substitution_support.mp he
      exact mem_finite_substitution_support.mpr ⟨by rw [← includeExponent_pushExponents, heq],
        (extendExponents_apply_include h x e).trans_ne hn⟩
    · rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      rintro e ⟨heq, hn⟩
      obtain ⟨a, ha, rfl⟩ := (support_extendExponents h x).subset hn
      exact ⟨a, ⟨includeExponent_injective h ((includeExponent_pushExponents h φ a).trans heq),
        ha⟩, rfl⟩
    · exact fun e _ => (extendExponents_apply_include h x e).symm
  · obtain ⟨e, rfl, he⟩ := exists_of_substitute_ne_zero hd
    obtain ⟨a, _, rfl⟩ := (support_extendExponents h x).subset he
    exact (mem_range_includeExponent_iff h _).mp ⟨_, includeExponent_pushExponents h φ a⟩

/-- Extension of exponents commutes with convolution by a biadditive coefficient map. -/
lemma extendExponents_convolution {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    extendExponents h (f.convolution g α) =
      (extendExponents h f).convolution (extendExponents h g) α := by
  refine extendExponents_eq h (fun d => ?_) (fun d hd => ?_)
  · have hinj := includeExponent_injective (ι := ι) h
    refine Finset.sum_nbij (Prod.map (includeExponent h) (includeExponent h))
      ?_ (hinj.prodMap hinj).injOn ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [Set.Finite.mem_toFinset] at hp ⊢
      obtain ⟨hab, ha, hb⟩ := hp
      exact ⟨(map_add (includeExponent h) a b).symm.trans (congrArg (includeExponent h) hab),
        (extendExponents_apply_include h f a).trans_ne ha,
        (extendExponents_apply_include h g b).trans_ne hb⟩
    · rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
      obtain ⟨x, hx, rfl⟩ := (support_extendExponents h f).subset ha
      obtain ⟨y, hy, rfl⟩ := (support_extendExponents h g).subset hb
      exact ⟨(x, y), ⟨hinj ((map_add (includeExponent h) x y).trans hab), hx, hy⟩, rfl⟩
    · intro p _
      exact congrArg₂ (fun a b => α a b) (extendExponents_apply_include h f p.1).symm
        (extendExponents_apply_include h g p.2).symm
  · obtain ⟨a, ha, b, hb, rfl⟩ := NovikovSeries.support_convolution_subset _ _ α hd
    exact fun i => add_mem (hasExponentSupport_extendExponents h f a ha i)
      (hasExponentSupport_extendExponents h g b hb i)

variable {A : Type*}

@[simp]
lemma extendExponents_mul [NonUnitalNonAssocSemiring A] (f g : NovikovSeries Γ ι A) :
    extendExponents h (f * g) = extendExponents h f * extendExponents h g :=
  extendExponents_convolution h f g AddMonoidHom.mul

variable [Semiring A]

/-- Extension by zero as a ring homomorphism. -/
noncomputable def extendExponentsRingHom : NovikovSeries Γ ι A →+* NovikovSeries Δ ι A where
  toFun := extendExponents h
  map_zero' := extendExponents_zero h
  map_one' := extendExponents_one h
  map_add' := extendExponents_add h
  map_mul' := extendExponents_mul h

@[simp]
lemma extendExponentsRingHom_apply (f : NovikovSeries Γ ι A) :
    extendExponentsRingHom h f = extendExponents h f := rfl

lemma extendExponentsRingHom_injective :
    Function.Injective (extendExponentsRingHom h : NovikovSeries Γ ι A → NovikovSeries Δ ι A) :=
  extendExponents_injective h

@[simp]
lemma extendExponents_algebraMapNovikov (a : A) :
    extendExponents h (algebraMapNovikov (Γ := Γ) (ι := ι) a) =
      algebraMapNovikov (Γ := Δ) (ι := ι) a := by
  change extendExponents h (NovikovSeries.monomial a 0) = NovikovSeries.monomial a 0
  rw [extendExponents_monomial, map_zero]

variable [AddCommMonoid M] [Module A M]

@[simp]
lemma extendExponents_smul (f : NovikovSeries Γ ι A) (m : NovikovSeries Γ ι M) :
    extendExponents h (f • m) = extendExponents h f • extendExponents h m :=
  extendExponents_convolution h f m (smulAddHom A M)

/-- Extension of module-valued series is semilinear over extension of scalar series. -/
noncomputable def extendExponentsLinearMap :
    NovikovSeries Γ ι M →ₛₗ[extendExponentsRingHom (A := A) (ι := ι) h] NovikovSeries Δ ι M where
  toFun := extendExponents h
  map_add' := extendExponents_add h
  map_smul' := extendExponents_smul (A := A) h

@[simp]
lemma extendExponentsLinearMap_apply (m : NovikovSeries Γ ι M) :
    extendExponentsLinearMap (A := A) h m = extendExponents h m := rfl

lemma extendExponentsLinearMap_injective :
    Function.Injective (extendExponentsLinearMap (A := A) h :
      NovikovSeries Γ ι M → NovikovSeries Δ ι M) :=
  extendExponents_injective h

end Novikov
