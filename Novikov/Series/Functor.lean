module

public import Novikov.Series.Basic -- shake: keep (series objects)
import Novikov.Series.Exact -- shake: keep (exactness of coefficient maps)
public import Novikov.Series.Map -- shake: keep (coefficient maps)
public import Novikov.Series.Ring -- shake: keep (ring maps and constants)
public import Novikov.Series.Substitute
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Novikov series as functors

Novikov series give an exact functor on additive commutative groups. For commutative rings,
coefficient maps and substitution give functoriality in the ring and finite variable set,
respectively. These two actions commute.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

universe uι uA

variable {S : Type*} [SetLike S ℝ] (Γ : S)

section Additive

variable (ι : Type uι) [Fintype ι]

/-- Novikov series as a functor of the additive coefficient group. -/
def novikovSeriesFunctor : AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι} where
  obj A := AddCommGrpCat.of (NovikovSeries Γ ι A)
  map f := AddCommGrpCat.ofHom (map (Γ := Γ) (ι := ι) f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (novikovSeriesFunctor Γ ι :
    AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}).Additive where
  map_add := rfl

@[simp]
lemma novikovSeriesFunctor_obj_coe (A : AddCommGrpCat.{uA}) :
    ((novikovSeriesFunctor Γ ι).obj A : Type (max uA uι)) = NovikovSeries Γ ι A := rfl

@[simp]
lemma novikovSeriesFunctor_map_hom {A B : AddCommGrpCat.{uA}} (f : A ⟶ B) :
    ((novikovSeriesFunctor Γ ι).map f).hom = map (Γ := Γ) (ι := ι) f.hom := rfl

/-- The Novikov series functor preserves exact short complexes. -/
theorem novikovSeriesFunctor_map_exact (K : ShortComplex AddCommGrpCat.{uA}) (hK : K.Exact) :
    (K.map (novikovSeriesFunctor Γ ι)).Exact := by
  rw [ShortComplex.ab_exact_iff_range_eq_ker] at hK ⊢
  exact map_exact K.f.hom K.g.hom hK

noncomputable instance : (novikovSeriesFunctor Γ ι :
    AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (novikovSeriesFunctor_map_exact Γ ι)

noncomputable instance : Limits.PreservesFiniteLimits
    (novikovSeriesFunctor Γ ι : AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}) :=
  (novikovSeriesFunctor Γ ι).preservesFiniteLimits_of_preservesHomology

noncomputable instance : Limits.PreservesFiniteColimits
    (novikovSeriesFunctor Γ ι : AddCommGrpCat.{uA} ⥤ AddCommGrpCat.{max uA uι}) :=
  (novikovSeriesFunctor Γ ι).preservesFiniteColimits_of_preservesHomology

end Additive

variable [AddSubmonoidClass S ℝ]

/-- Novikov series as a functor of the commutative coefficient ring. -/
noncomputable def novikovSeriesRingFunctor (ι : Type uι) [Fintype ι] :
    CommRingCat.{uA} ⥤ CommRingCat.{max uA uι} where
  obj A := CommRingCat.of (NovikovSeries Γ ι A)
  map f := CommRingCat.ofHom (mapRingHom (Γ := Γ) (ι := ι) f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma novikovSeriesRingFunctor_obj_coe (ι : Type uι) [Fintype ι] (A : CommRingCat.{uA}) :
    ((novikovSeriesRingFunctor Γ ι).obj A : Type (max uA uι)) = NovikovSeries Γ ι A := rfl

@[simp]
lemma novikovSeriesRingFunctor_map_hom (ι : Type uι) [Fintype ι]
    {A B : CommRingCat.{uA}} (f : A ⟶ B) :
    ((novikovSeriesRingFunctor Γ ι).map f).hom =
      mapRingHom (Γ := Γ) (ι := ι) f.hom := rfl

/-- Constant-series embeddings are natural in the coefficient ring. -/
noncomputable def algebraMapNovikovNatTrans (ι : Type uA) [Fintype ι] :
    𝟭 CommRingCat.{uA} ⟶
      (novikovSeriesRingFunctor Γ ι : CommRingCat.{uA} ⥤ CommRingCat.{uA}) where
  app A := CommRingCat.ofHom (algebraMapNovikov (Γ := Γ) (ι := ι) (A := A))
  naturality _ _ f := CommRingCat.hom_ext
    (mapRingHom_comp_algebraMapNovikov (Γ := Γ) (ι := ι) f.hom).symm

@[simp]
lemma algebraMapNovikovNatTrans_app_hom (ι : Type uA) [Fintype ι] (A : CommRingCat.{uA}) :
    ((algebraMapNovikovNatTrans Γ ι).app A).hom =
      algebraMapNovikov (Γ := Γ) (ι := ι) (A := A) := rfl

attribute [local instance] FintypeCat.fintype

/-- Novikov series as a covariant functor of the finite variable set. -/
noncomputable def novikovSeriesSubstitutionFunctor (A : CommRingCat.{uA}) :
    FintypeCat.{uι} ⥤ CommRingCat.{max uA uι} where
  obj ι := CommRingCat.of (NovikovSeries Γ ι A)
  map f := CommRingCat.ofHom (substituteRingHom (Γ := Γ) (A := A) (fun i => f i))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x => substitute_id x)
  map_comp f g := CommRingCat.hom_ext
    (RingHom.ext fun x => substitute_comp (fun i => f i) (fun j => g j) x)

@[simp]
lemma novikovSeriesSubstitutionFunctor_obj_coe (A : CommRingCat.{uA}) (ι : FintypeCat.{uι}) :
    ((novikovSeriesSubstitutionFunctor Γ A).obj ι : Type (max uA uι)) =
      NovikovSeries Γ ι A := rfl

@[simp]
lemma novikovSeriesSubstitutionFunctor_map_hom (A : CommRingCat.{uA}) {ι ι' : FintypeCat.{uι}}
    (f : ι ⟶ ι') :
    ((novikovSeriesSubstitutionFunctor Γ A).map f).hom =
      substituteRingHom (Γ := Γ) (A := A) (fun i => f i) := rfl

/-- Coefficient ring maps are natural in the variable set. -/
noncomputable def novikovSeriesMapRingHomNatTrans {A B : CommRingCat.{uA}} (q : A ⟶ B) :
    (novikovSeriesSubstitutionFunctor Γ A : FintypeCat.{uι} ⥤ CommRingCat.{max uA uι}) ⟶
    novikovSeriesSubstitutionFunctor Γ B where
  app ι := CommRingCat.ofHom (mapRingHom (Γ := Γ) (ι := ι) q.hom)
  naturality _ _ f := CommRingCat.hom_ext
    (RingHom.ext fun x => mapRingHom_substitute q.hom (fun i => f i) x)

@[simp]
lemma novikovSeriesMapRingHomNatTrans_app_hom {A B : CommRingCat.{uA}} (q : A ⟶ B)
    (ι : FintypeCat.{uι}) :
    ((novikovSeriesMapRingHomNatTrans Γ q).app ι).hom =
      mapRingHom (Γ := Γ) (ι := ι) q.hom := rfl

end Novikov
