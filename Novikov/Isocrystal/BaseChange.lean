module

public import Novikov.Isocrystal.Basic
public import Novikov.Isocrystal.Abstract.BaseChange
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit scalar extension)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.Series.Frobenius -- shake: keep (coefficientwise naturality)
public import Novikov.Series.Ring -- shake: keep (coefficient maps)
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Coefficient base change of Novikov isocrystals

`NovikovIsocrystal.baseChangeFunctor` specializes scalar extension of semilinear modules.
The identity and composition comparisons use functoriality of the coefficientwise map.
-/

@[expose] public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace Novikov

open Isocrystal.Abstract

universe u v w x

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]

/-- The coefficientwise map on real Novikov series. -/
noncomputable abbrev realNovikovSeriesMap (f : A →+* B) :
    RealNovikovSeries A →+* RealNovikovSeries B := mapRingHom f

/-- The scalar action on series induced by the specified coefficient map. -/
noncomputable abbrev realNovikovSeriesAlgebra (f : A →+* B) :
    Algebra (RealNovikovSeries A) (RealNovikovSeries B) := (realNovikovSeriesMap f).toAlgebra

/-- A coefficient map induces a morphism of rings with Frobenius. -/
noncomputable abbrev Isocrystal.Abstract.realNovikovRingWithAutHom (f : A →+* B) :
    RingWithAut.Hom (realNovikovRingWithAut (Λ := Λ) A) (realNovikovRingWithAut (Λ := Λ) B) where
  toRingHom := realNovikovSeriesMap f
  intertwines := ⟨RingHom.ext fun s => frobenius_comp_map (Λ := Λ) f.toAddMonoidHom s⟩

namespace NovikovIsocrystal

section

variable (f : A →+* B) {M N : NovikovIsocrystal.{u, w} (Λ := Λ) A}

/-- Extend the coefficients of an isocrystal along `f`. -/
noncomputable def baseChange (M : NovikovIsocrystal (Λ := Λ) A) : NovikovIsocrystal (Λ := Λ) B :=
  SemilinearModule.baseChange (realNovikovRingWithAutHom f) M

lemma baseChange_M (M : NovikovIsocrystal (Λ := Λ) A) :
    (M.baseChange f).M = LinearAlgebra.baseChangeAlong (realNovikovSeriesMap f) M.M := rfl

@[simp]
lemma baseChange_frobeniusEquiv_tmul (M : NovikovIsocrystal (Λ := Λ) A)
    (b : RealNovikovSeries B) (m : M.M) :
    (M.baseChange f).frobeniusEquiv (b ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] m) =
      frobeniusRingHom (Λ := Λ) b ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f]
        M.frobeniusEquiv m := rfl

/-- Extend the coefficients of a morphism of isocrystals. -/
noncomputable def Hom.baseChange (φ : M ⟶ N) : M.baseChange f ⟶ N.baseChange f :=
  SemilinearModule.Hom.baseChange (realNovikovRingWithAutHom f) φ

@[simp]
lemma Hom.baseChange_toLinearMap (φ : M ⟶ N) :
    (Hom.baseChange f φ).toLinearMap =
      LinearAlgebra.baseChangeMap (realNovikovSeriesMap f) φ.toLinearMap := rfl

@[simp]
lemma Hom.baseChange_tmul (φ : M ⟶ N) (b : RealNovikovSeries B) (m : M.M) :
    Hom.baseChange f φ (b ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] m) =
      b ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] φ m := rfl

/-- Coefficient base change as an additive functor. -/
noncomputable def baseChangeFunctor : NovikovIsocrystal.{u, w} (Λ := Λ) A ⥤
    NovikovIsocrystal.{v, max v w} (Λ := Λ) B :=
  SemilinearModule.baseChangeFunctor (realNovikovRingWithAutHom f)

@[simp]
lemma baseChangeFunctor_obj (M : NovikovIsocrystal (Λ := Λ) A) :
    (baseChangeFunctor f).obj M = M.baseChange f := rfl

@[simp 900]
lemma baseChangeFunctor_map (φ : M ⟶ N) :
    (baseChangeFunctor f).map φ = Hom.baseChange f φ := rfl

instance : (baseChangeFunctor (Λ := Λ) f).Additive :=
  SemilinearModule.baseChangeFunctorAdditive (realNovikovRingWithAutHom f)

@[simp]
lemma Hom.baseChange_zero (M N : NovikovIsocrystal (Λ := Λ) A) :
    Hom.baseChange f (0 : M ⟶ N) = 0 := (baseChangeFunctor f).map_zero _ _

@[simp]
lemma Hom.baseChange_add (φ ψ : M ⟶ N) :
    Hom.baseChange f (φ + ψ) = Hom.baseChange f φ + Hom.baseChange f ψ :=
  (baseChangeFunctor f).map_add (f := φ) (g := ψ)

end

/-! ## Identity and composition -/

variable (A) in
/-- Base change along the identity is naturally isomorphic to the identity functor. -/
noncomputable def baseChangeIdIso :
    baseChangeFunctor (Λ := Λ) (RingHom.id A) ≅ 𝟭 (NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :=
  SemilinearModule.baseChangeIdIsoOfEq (realNovikovRingWithAutHom (Λ := Λ) (RingHom.id A))
    (by ext s d; rfl)

section

variable (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)

-- Evaluate components before `Functor.id_obj`, `Functor.comp_obj` and `baseChangeFunctor_obj`
-- simplify the source and target of the morphism coercion.
@[simp↓]
lemma baseChangeIdIso_hom_tmul (r : RealNovikovSeries A) (m : M.M) :
    (baseChangeIdIso (Λ := Λ) A).hom.app M
      (r ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (RingHom.id A)] m) = r • m :=
  LinearAlgebra.baseChangeIdLinearEquivOfEq_tmul
    (f := realNovikovSeriesMap (RingHom.id A)) (by ext s d; rfl) M.M r m

@[simp↓]
lemma baseChangeIdIso_inv_apply (m : M.M) :
    (baseChangeIdIso (Λ := Λ) A).inv.app M m =
      (1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (RingHom.id A)] m :=
  LinearAlgebra.baseChangeIdLinearEquivOfEq_symm_apply
    (f := realNovikovSeriesMap (RingHom.id A)) (by ext s d; rfl) M.M m

end

variable (f : A →+* B) (g : B →+* C)

/-- Iterated coefficient base change agrees naturally with base change along the composite. -/
noncomputable def baseChangeCompIso :
    (baseChangeFunctor f : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A ⥤ _) ⋙
      baseChangeFunctor g ≅ baseChangeFunctor (g.comp f) :=
  SemilinearModule.baseChangeCompIsoOfEq (realNovikovRingWithAutHom f)
    (realNovikovRingWithAutHom g) (realNovikovRingWithAutHom (g.comp f))
    (mapRingHom_comp f g).symm

variable (M : NovikovIsocrystal.{u, max u (max v (max w x))} (Λ := Λ) A)

@[simp↓]
lemma baseChangeCompIso_hom_tmul (c : RealNovikovSeries C) (b : RealNovikovSeries B) (m : M.M) :
    (baseChangeCompIso (Λ := Λ) f g).hom.app M
      (c ⊗ₜ[RealNovikovSeries B,realNovikovSeriesMap g]
        (b ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] m)) =
      (realNovikovSeriesMap g b * c) ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (g.comp f)] m :=
  LinearAlgebra.baseChangeAssocOfEq_tmul (realNovikovSeriesMap f) (realNovikovSeriesMap g)
    (mapRingHom_comp f g).symm M.M c b m

@[simp↓]
lemma baseChangeCompIso_inv_tmul (c : RealNovikovSeries C) (m : M.M) :
    (baseChangeCompIso (Λ := Λ) f g).inv.app M
      (c ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (g.comp f)] m) =
      c ⊗ₜ[RealNovikovSeries B,realNovikovSeriesMap g]
        (LinearAlgebra.baseChangeUnit (realNovikovSeriesMap f) m) :=
  LinearAlgebra.baseChangeAssocOfEq_symm_tmul (realNovikovSeriesMap f) (realNovikovSeriesMap g)
    (mapRingHom_comp f g).symm M.M c m

end NovikovIsocrystal
end Novikov
