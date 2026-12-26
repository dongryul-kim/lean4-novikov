module

public import Novikov.Isocrystal.BaseChange
public import Novikov.Isocrystal.Equiv -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (identity comparison)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.Isocrystal.Abstract.BaseChange -- shake: keep (coherence)

/-!
# Coherence for coefficient base change of Novikov isocrystals

This file packages identity and composition coherence for concrete coefficient
base change. The carrier equivalences and their naturality are inherited from
the generic scalar-extension API in `Novikov.LinearAlgebra`.

## Main declarations

* `NovikovIsocrystal.baseChangeIdIso`: identity-base-change coherence.
* `NovikovIsocrystal.baseChangeCompIso`: composition-base-change coherence.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov

universe u v w x

variable {Λ : ℝ} [Fact (Λ > 1)]

namespace NovikovIsocrystal

open Isocrystal.Abstract

private lemma realNovikovSeriesMap_id (A : Type u) [CommRing A] :
    mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (RingHom.id A) =
      RingHom.id (RealNovikovSeries A) := by
  ext s d
  rfl

/-- The carrier equivalence comparing coefficient base change along the identity
map with the original isocrystal. -/
noncomputable def baseChangeIdLinearEquiv
    (A : Type u) [CommRing A]
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    (baseChange (RingHom.id A) M).M ≃ₗ[RealNovikovSeries A] M.M :=
  Novikov.LinearAlgebra.baseChangeIdLinearEquivOfEq
    (by exact realNovikovSeriesMap_id A) M.M

/-- The identity-base-change carrier equivalence on a pure tensor. -/
@[simp]
lemma baseChangeIdLinearEquiv_tmul
    (A : Type u) [CommRing A]
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    (r : RealNovikovSeries A) (m : M.M) :
    baseChangeIdLinearEquiv A M
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries A) :=
        realNovikovSeriesAlgebra (RingHom.id A)
       r ⊗ₜ[RealNovikovSeries A] m) = r • m :=
  Novikov.LinearAlgebra.baseChangeIdLinearEquivOfEq_tmul
    (realNovikovSeriesMap_id A) M.M r m

/-- The inverse identity-base-change equivalence inserts a unit tensor. -/
@[simp]
lemma baseChangeIdLinearEquiv_symm_apply
    (A : Type u) [CommRing A]
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) (m : M.M) :
    (baseChangeIdLinearEquiv A M).symm m =
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries A) :=
        realNovikovSeriesAlgebra (RingHom.id A)
       letI : Module (RealNovikovSeries A) (RealNovikovSeries A) :=
        Algebra.toModule
       (1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m) :=
  Novikov.LinearAlgebra.baseChangeIdLinearEquivOfEq_symm_apply
    (realNovikovSeriesMap_id A) M.M m

/-- Coefficient base change along the identity map is naturally isomorphic to
the identity functor. -/
@[no_expose]
noncomputable def baseChangeIdIso
    (A : Type u) [CommRing A] :
    baseChangeFunctor (Λ := Λ) (RingHom.id A) ≅
      𝟭 (NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :=
  SemilinearModule.baseChangeIdIsoOfEq (realNovikovRingWithAutHom (Λ := Λ) (RingHom.id A))
    (realNovikovSeriesMap_id A)

@[simp]
lemma baseChangeIdIso_hom_toLinearMap
    (A : Type u) [CommRing A]
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    ((baseChangeIdIso (Λ := Λ) A).hom.app M).toLinearMap =
      (baseChangeIdLinearEquiv A M).toLinearMap := by
  rfl

@[simp]
lemma baseChangeIdIso_inv_toLinearMap
    (A : Type u) [CommRing A]
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    ((baseChangeIdIso (Λ := Λ) A).inv.app M).toLinearMap =
      (baseChangeIdLinearEquiv A M).symm.toLinearMap := by
  rfl

private lemma realNovikovSeriesMap_comp
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) g).comp
        (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) =
      mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (g.comp f) :=
  (mapRingHom_comp (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f g).symm

/-- The carrier equivalence comparing iterated coefficient base change with
base change along the composite coefficient map. -/
noncomputable def baseChangeCompLinearEquiv
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A) :
    (baseChange g (baseChange f M)).M ≃ₗ[RealNovikovSeries C]
      (baseChange (g.comp f) M).M :=
  Novikov.LinearAlgebra.baseChangeAssocOfEq
    (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f)
    (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) g)
    (by exact realNovikovSeriesMap_comp f g) M.M

/-- The iterated coefficient-base-change equivalence on a nested pure tensor. -/
@[simp]
lemma baseChangeCompLinearEquiv_tmul
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A)
    (c : RealNovikovSeries C) (b : RealNovikovSeries B) (m : M.M) :
    baseChangeCompLinearEquiv f g M
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra f
       letI : Algebra (RealNovikovSeries B) (RealNovikovSeries C) :=
        realNovikovSeriesAlgebra g
       c ⊗ₜ[RealNovikovSeries B] (b ⊗ₜ[RealNovikovSeries A] m)) =
      (letI : Algebra (RealNovikovSeries B) (RealNovikovSeries C) :=
        realNovikovSeriesAlgebra g
       letI : Algebra (RealNovikovSeries A) (RealNovikovSeries C) :=
        realNovikovSeriesAlgebra (g.comp f)
       (b • c) ⊗ₜ[RealNovikovSeries A] m) :=
  Novikov.LinearAlgebra.baseChangeAssocOfEq_tmul _ _
    (realNovikovSeriesMap_comp f g) M.M c b m

/-- The inverse iterated-base-change equivalence inserts a unit tensor at the
intermediate coefficient ring. -/
@[simp]
lemma baseChangeCompLinearEquiv_symm_tmul
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A)
    (c : RealNovikovSeries C) (m : M.M) :
    (baseChangeCompLinearEquiv f g M).symm
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries C) :=
        realNovikovSeriesAlgebra (g.comp f)
       c ⊗ₜ[RealNovikovSeries A] m) =
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra f
       letI : Algebra (RealNovikovSeries B) (RealNovikovSeries C) :=
        realNovikovSeriesAlgebra g
       c ⊗ₜ[RealNovikovSeries B]
        ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m)) :=
  Novikov.LinearAlgebra.baseChangeAssocOfEq_symm_tmul _ _
    (realNovikovSeriesMap_comp f g) M.M c m

/-- Successive coefficient base change is naturally isomorphic to coefficient
base change along the composite map. -/
@[no_expose]
noncomputable def baseChangeCompIso
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    (baseChangeFunctor f :
        NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A ⥤
          NovikovIsocrystal.{v, max u (max v (max w x))} (Λ := Λ) B) ⋙
      (baseChangeFunctor g :
        NovikovIsocrystal.{v, max u (max v (max w x))} (Λ := Λ) B ⥤
          NovikovIsocrystal.{w, max u (max v (max w x))} (Λ := Λ) C) ≅
      (baseChangeFunctor (g.comp f) :
        NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A ⥤
          NovikovIsocrystal.{w, max u (max v (max w x))} (Λ := Λ) C) :=
  SemilinearModule.baseChangeCompIsoOfEq (realNovikovRingWithAutHom (Λ := Λ) f)
    (realNovikovRingWithAutHom (Λ := Λ) g) (realNovikovRingWithAutHom (Λ := Λ) (g.comp f))
    (realNovikovSeriesMap_comp f g)

@[simp]
lemma baseChangeCompIso_hom_toLinearMap
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A) :
    ((baseChangeCompIso f g).hom.app M).toLinearMap =
      (baseChangeCompLinearEquiv f g M).toLinearMap := by
  rfl

@[simp]
lemma baseChangeCompIso_inv_toLinearMap
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A) :
    ((baseChangeCompIso f g).inv.app M).toLinearMap =
      (baseChangeCompLinearEquiv f g M).symm.toLinearMap := by
  rfl


end NovikovIsocrystal

end Novikov
