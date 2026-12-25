module

public import Novikov.Isocrystal.Abstract.Category
public import Novikov.Miscellany.SemilinearCoherence

/-!
# Base change of abstract semilinear modules

A morphism of rings with automorphism induces scalar extension on finite-projective
semilinear modules. This file packages scalar extension as an additive functor
and supplies the identity and composition comparisons needed by later concrete
isocrystal and descent constructions.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Isocrystal.Abstract

open Novikov.Miscellany

universe u v w x

namespace SemilinearModule

variable {C : RingWithAut.{u}} {D : RingWithAut.{v}}

/-- Scalar extension of a semilinear module along a compatible coefficient map. -/
noncomputable def baseChange (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, w} C) :
    SemilinearModule.{v, max v w} D :=
  letI : Algebra C.R D.R := F.toRingHom.toAlgebra
  { M := D.R ⊗[C.R] M.M
    instFinite := Module.Finite.base_change C.R D.R M.M
    instProjective := baseChange_projective (R := C.R) (S := D.R) (P := M.M)
    semilinearAut := baseChangeSemilinearMapEquiv F.toRingHom C.σ D.σ
      F.intertwines M.M M.M M.semilinearAut }

/-- The carrier of semilinear coefficient base change is the standard tensor product. -/
lemma baseChange_M (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, w} C) :
    (M.baseChange F).M =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.R ⊗[C.R] M.M) :=
  rfl

/-- The semilinear automorphism on a scalar extension, evaluated on a pure tensor. -/
@[simp]
lemma baseChange_semilinearAut_tmul (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, w} C) (d : D.R) (m : M.M) :
    (M.baseChange F).semilinearAut
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       d ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.σ d ⊗ₜ[C.R] M.semilinearAut m) :=
  baseChangeSemilinearMapEquiv_tmul F.toRingHom C.σ D.σ
    F.intertwines M.M M.M M.semilinearAut d m

private lemma baseChange_commute (F : RingWithAut.Hom C D)
    {M N : SemilinearModule.{u, w} C} (φ : Hom M N)
    (x : baseChangeAlong F.toRingHom M.M) :
    baseChangeSemilinearMapEquiv F.toRingHom C.σ D.σ F.intertwines
        N.M N.M N.semilinearAut
        (Novikov.Miscellany.baseChangeMap F.toRingHom φ.toLinearMap x) =
      Novikov.Miscellany.baseChangeMap F.toRingHom φ.toLinearMap
        (baseChangeSemilinearMapEquiv F.toRingHom C.σ D.σ F.intertwines
          M.M M.M M.semilinearAut x) :=
  baseChangeSemilinearMapEquiv_baseChangeMap F.toRingHom C.σ D.σ
    F.intertwines M.semilinearAut N.semilinearAut φ.toLinearMap φ.toLinearMap
    φ.commute x

namespace Hom

/-- Scalar extension of a morphism of semilinear modules. -/
noncomputable def baseChange (F : RingWithAut.Hom C D)
    {M N : SemilinearModule.{u, w} C} (φ : Hom M N) :
    Hom (M.baseChange F) (N.baseChange F) :=
  letI : Algebra C.R D.R := F.toRingHom.toAlgebra
  { toLinearMap := Novikov.Miscellany.baseChangeMap F.toRingHom φ.toLinearMap
    commute := by exact baseChange_commute F φ }

@[simp]
lemma baseChange_toLinearMap (F : RingWithAut.Hom C D)
    {M N : SemilinearModule.{u, w} C} (φ : Hom M N) :
    (φ.baseChange F).toLinearMap =
      Novikov.Miscellany.baseChangeMap F.toRingHom φ.toLinearMap :=
  rfl

@[simp]
lemma baseChange_tmul (F : RingWithAut.Hom C D)
    {M N : SemilinearModule.{u, w} C} (φ : Hom M N)
    (d : D.R) (m : M.M) :
    (φ.baseChange F)
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       d ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       d ⊗ₜ[C.R] φ m) :=
  Novikov.Miscellany.baseChangeMap_tmul F.toRingHom φ.toLinearMap d m

end Hom

private noncomputable def isoOfLinearEquiv
    {M N : SemilinearModule.{u, w} C} (e : M.M ≃ₗ[C.R] N.M)
    (h : ∀ x, N.semilinearAut (e x) = e (M.semilinearAut x)) : M ≅ N where
  hom :=
    { toLinearMap := e.toLinearMap
      commute := h }
  inv :=
    { toLinearMap := e.symm.toLinearMap
      commute := by
        intro y
        apply e.injective
        calc
          e (M.semilinearAut (e.symm y)) =
              N.semilinearAut (e (e.symm y)) := (h (e.symm y)).symm
          _ = N.semilinearAut y := congrArg N.semilinearAut (e.apply_symm_apply y)
          _ = e (e.symm (N.semilinearAut y)) :=
            (e.apply_symm_apply (N.semilinearAut y)).symm }
  hom_inv_id := by
    apply hom_ext
    apply LinearMap.ext
    exact e.symm_apply_apply
  inv_hom_id := by
    apply hom_ext
    apply LinearMap.ext
    exact e.apply_symm_apply

/-- Coefficient base change as a functor on semilinear modules. -/
noncomputable def baseChangeFunctor (F : RingWithAut.Hom C D) :
    SemilinearModule.{u, w} C ⥤ SemilinearModule.{v, max v w} D where
  obj M := M.baseChange F
  map φ := φ.baseChange F
  map_id M := by
    apply hom_ext
    let : Algebra C.R D.R := F.toRingHom.toAlgebra
    exact LinearMap.baseChange_id
  map_comp φ ψ := by
    apply hom_ext
    let : Algebra C.R D.R := F.toRingHom.toAlgebra
    exact LinearMap.baseChange_comp (A := D.R) φ.toLinearMap ψ.toLinearMap

@[simp]
lemma baseChangeFunctor_obj (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, w} C) :
    (baseChangeFunctor F).obj M = M.baseChange F :=
  rfl

@[simp]
lemma baseChangeFunctor_map (F : RingWithAut.Hom C D)
    {M N : SemilinearModule.{u, w} C} (φ : M ⟶ N) :
    (baseChangeFunctor F).map φ = φ.baseChange F :=
  rfl

/-- Coefficient base change is additive on semilinear-module morphisms. -/
noncomputable instance baseChangeFunctorAdditive (F : RingWithAut.Hom C D) :
    (baseChangeFunctor F).Additive where
  map_add := by
    intro M N φ ψ
    apply hom_ext
    let : Algebra C.R D.R := F.toRingHom.toAlgebra
    exact LinearMap.baseChange_add φ.toLinearMap ψ.toLinearMap

/-- The underlying linear equivalence for identity coefficient base change. -/
noncomputable def baseChangeIdLinearEquiv
    (M : SemilinearModule.{u, max u w} C) :
    (M.baseChange (RingWithAut.Hom.id C)).M ≃ₗ[C.R] M.M :=
  Novikov.Miscellany.baseChangeIdLinearEquivOfEq rfl M.M

/-- The identity-base-change linear equivalence on a pure tensor. -/
@[simp]
lemma baseChangeIdLinearEquiv_tmul
    (M : SemilinearModule.{u, max u w} C) (c : C.R) (m : M.M) :
    baseChangeIdLinearEquiv M
        (letI : Algebra C.R C.R := (RingHom.id C.R).toAlgebra
         c ⊗ₜ[C.R] m) = c • m :=
  Novikov.Miscellany.baseChangeIdLinearEquivOfEq_tmul rfl M.M c m

private lemma baseChangeIdIso_commute
    (M : SemilinearModule.{u, max u w} C)
    (x : (M.baseChange (RingWithAut.Hom.id C)).M) :
    M.semilinearAut (baseChangeIdLinearEquiv M x) =
      baseChangeIdLinearEquiv M
        ((M.baseChange (RingWithAut.Hom.id C)).semilinearAut x) :=
  baseChangeSemilinearMapEquiv_baseChangeIdLinearEquivOfEq rfl C.σ
    (RingEquivIntertwines.id C.σ) M.M M.semilinearAut x

private noncomputable def baseChangeIdIsoApp
    (M : SemilinearModule.{u, max u w} C) :
    M.baseChange (RingWithAut.Hom.id C) ≅ M :=
  isoOfLinearEquiv (baseChangeIdLinearEquiv M) (baseChangeIdIso_commute M)

/-- Scalar extension along the identity coefficient map is naturally isomorphic
 to the identity functor. -/
@[no_expose]
noncomputable def baseChangeIdIso (C : RingWithAut.{u}) :
    baseChangeFunctor (RingWithAut.Hom.id C) ≅
      𝟭 (SemilinearModule.{u, max u w} C) :=
  NatIso.ofComponents
    (fun M => baseChangeIdIsoApp M)
    (fun {M N} φ => by
      apply hom_ext
      change (baseChangeIdLinearEquiv N).toLinearMap.comp
          (Novikov.Miscellany.baseChangeMap (RingHom.id C.R) φ.toLinearMap) =
        φ.toLinearMap.comp (baseChangeIdLinearEquiv M).toLinearMap
      apply LinearMap.ext
      intro x
      exact Novikov.Miscellany.baseChangeIdLinearEquivOfEq_naturality
        rfl φ.toLinearMap x)

@[simp]
lemma baseChangeIdIso_hom (C : RingWithAut.{u})
    (M : SemilinearModule.{u, max u w} C) :
    ((baseChangeIdIso C).hom.app M).toLinearMap =
      (baseChangeIdLinearEquiv M).toLinearMap := by
  rfl

@[simp]
lemma baseChangeIdIso_inv (C : RingWithAut.{u})
    (M : SemilinearModule.{u, max u w} C) :
    ((baseChangeIdIso C).inv.app M).toLinearMap =
      (baseChangeIdLinearEquiv M).symm.toLinearMap := by
  rfl

/-- The underlying linear equivalence comparing iterated coefficient base change
with base change along the composite coefficient map. -/
noncomputable def baseChangeCompLinearEquiv {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C) :
    ((M.baseChange F).baseChange G).M ≃ₗ[E.R]
      (M.baseChange (G.comp F)).M := by
  letI : Algebra C.R D.R := F.toRingHom.toAlgebra
  letI : Algebra D.R E.R := G.toRingHom.toAlgebra
  letI : Algebra C.R E.R := (G.toRingHom.comp F.toRingHom).toAlgebra
  exact Novikov.Miscellany.baseChangeAssoc F.toRingHom G.toRingHom M.M

/-- The iterated-base-change comparison on a pure tensor. -/
@[simp]
lemma baseChangeCompLinearEquiv_tmul {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C)
    (e : E.R) (d : D.R) (m : M.M) :
    baseChangeCompLinearEquiv F G M
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         letI : Algebra D.R E.R := G.toRingHom.toAlgebra
         e ⊗ₜ[D.R] (d ⊗ₜ[C.R] m)) =
      (letI : Algebra D.R E.R := G.toRingHom.toAlgebra
       letI : Algebra C.R E.R := (G.toRingHom.comp F.toRingHom).toAlgebra
       (d • e) ⊗ₜ[C.R] m) :=
  Novikov.Miscellany.baseChange_assoc_tmul F.toRingHom G.toRingHom e d m

private lemma baseChangeComp_commute_raw {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C)
    (z : baseChangeAlong G.toRingHom (baseChangeAlong F.toRingHom M.M)) :
    baseChangeSemilinearMapEquiv (G.toRingHom.comp F.toRingHom) C.σ E.σ
        (G.intertwines.comp F.intertwines) M.M M.M M.semilinearAut
        (Novikov.Miscellany.baseChangeAssoc F.toRingHom G.toRingHom M.M z) =
      Novikov.Miscellany.baseChangeAssoc F.toRingHom G.toRingHom M.M
        (baseChangeSemilinearMapEquiv G.toRingHom D.σ E.σ G.intertwines
          (baseChangeAlong F.toRingHom M.M) (baseChangeAlong F.toRingHom M.M)
          (baseChangeSemilinearMapEquiv F.toRingHom C.σ D.σ F.intertwines
            M.M M.M M.semilinearAut) z) :=
  baseChangeSemilinearMapEquiv_baseChange_assoc_eq F.toRingHom G.toRingHom
    rfl C.σ D.σ E.σ F.intertwines G.intertwines
    (G.intertwines.comp F.intertwines) M.M M.semilinearAut z

private lemma baseChangeCompIso_commute {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C)
    (z : ((M.baseChange F).baseChange G).M) :
    (M.baseChange (G.comp F)).semilinearAut
        (baseChangeCompLinearEquiv F G M z) =
      baseChangeCompLinearEquiv F G M
        (((M.baseChange F).baseChange G).semilinearAut z) := by
  exact baseChangeComp_commute_raw F G M z

private noncomputable def baseChangeCompIsoApp {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C) :
    (M.baseChange F).baseChange G ≅ M.baseChange (G.comp F) :=
  isoOfLinearEquiv (baseChangeCompLinearEquiv F G M)
    (baseChangeCompIso_commute F G M)

/-- Iterated coefficient base change is naturally isomorphic to base change
along the composite coefficient map. -/
@[no_expose]
noncomputable def baseChangeCompIso {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E) :
    (baseChangeFunctor F :
        SemilinearModule.{u, max u (max v (max w x))} C ⥤
          SemilinearModule.{v, max u (max v (max w x))} D) ⋙
      (baseChangeFunctor G :
        SemilinearModule.{v, max u (max v (max w x))} D ⥤
          SemilinearModule.{w, max u (max v (max w x))} E) ≅
      (baseChangeFunctor (G.comp F) :
        SemilinearModule.{u, max u (max v (max w x))} C ⥤
          SemilinearModule.{w, max u (max v (max w x))} E) :=
  NatIso.ofComponents
    (fun M => baseChangeCompIsoApp F G M)
    (fun {M N} φ => by
      apply hom_ext
      change (baseChangeCompLinearEquiv F G N).toLinearMap.comp
          (Novikov.Miscellany.baseChangeMap G.toRingHom
            (Novikov.Miscellany.baseChangeMap F.toRingHom φ.toLinearMap)) =
        (Novikov.Miscellany.baseChangeMap
          (G.toRingHom.comp F.toRingHom) φ.toLinearMap).comp
            (baseChangeCompLinearEquiv F G M).toLinearMap
      exact Novikov.Miscellany.baseChange_assoc_baseChangeMap_naturality
        F.toRingHom G.toRingHom φ.toLinearMap)

@[simp]
lemma baseChangeCompIso_hom {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C) :
    ((baseChangeCompIso F G).hom.app M).toLinearMap =
      (baseChangeCompLinearEquiv F G M).toLinearMap := by
  rfl

@[simp]
lemma baseChangeCompIso_inv {E : RingWithAut.{w}}
    (F : RingWithAut.Hom C D) (G : RingWithAut.Hom D E)
    (M : SemilinearModule.{u, max u (max v (max w x))} C) :
    ((baseChangeCompIso F G).inv.app M).toLinearMap =
      (baseChangeCompLinearEquiv F G M).symm.toLinearMap := by
  rfl

end SemilinearModule
end Novikov.Isocrystal.Abstract
