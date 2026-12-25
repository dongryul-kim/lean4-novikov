module

public import Novikov.LinearAlgebra.Projective.Basic
public import Novikov.LinearAlgebra.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Scalar extension of finite projective modules
-/

@[expose] public section

namespace Novikov.LinearAlgebra

open CategoryTheory LinearMap TensorProduct

universe u v w

section

variable {R : Type*} [CommRing R]

/-- If `P` is a projective `R`-module, then `S ⊗[R] P` is a projective `S`-module. -/
lemma baseChange_projective {S : Type*} [CommRing S] [Algebra R S]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Projective R P] :
    Module.Projective S (TensorProduct R S P) := by
  infer_instance

end

section FaithfulBaseChange

/-- If `R → S` is injective and `M` is flat over `R`, then `m ↦ 1 ⊗ m` is
injective after base change to `S`. -/
lemma one_tmul_injective_of_injective
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hAlg : Function.Injective (algebraMap R S)) :
    Function.Injective (fun m : M => ((1 : S) ⊗ₜ[R] m : S ⊗[R] M)) := by
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hAlg
  exact Module.Flat.tensorProduct_mk_injective R M S

/-- Base change along an injective ring map reflects equality of linear maps
whose codomain is flat. -/
lemma linearMap_eq_of_baseChange_eq_of_injective
    {R S X Y : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module.Flat R Y]
    (hAlg : Function.Injective (algebraMap R S))
    {f g : X →ₗ[R] Y}
    (h : LinearMap.baseChange S f = LinearMap.baseChange S g) :
    f = g := by
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hAlg
  exact (LinearMap.baseChange_inj R X S).mp h

end FaithfulBaseChange

/-- Base change of a finite projective module along a ring homomorphism. -/
noncomputable def FiniteProjectiveModule.baseChange {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule A) : FiniteProjectiveModule B :=
  letI : Algebra A B := f.toAlgebra
  { M := B ⊗[A] P.M
    instFinite := inferInstance
    instProjective := baseChange_projective (R := A) (S := B) (P := P.M)
  }

namespace FiniteProjectiveModule

universe uA uB uC uM

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [CommRing A] [CommRing B] [CommRing C]

/-- Scalar extension along an explicit ring homomorphism, as a functor on the
canonical category of finite projective modules. -/
noncomputable def baseChangeFunctor (f : A →+* B) :
    FiniteProjectiveModule.{uA, uM} A ⥤
      FiniteProjectiveModule.{uB, max uB uM} B where
  obj P := P.baseChange f
  map {P Q} g :=
    letI : Algebra A B := f.toAlgebra
    LinearMap.baseChange B g
  map_id P := by
    let : Algebra A B := f.toAlgebra
    exact LinearMap.baseChange_id
  map_comp g h := by
    let : Algebra A B := f.toAlgebra
    exact LinearMap.baseChange_comp (A := B) g h

/-- The carrier of scalar extension is the corresponding tensor product. -/
lemma baseChange_M (f : A →+* B)
    (P : FiniteProjectiveModule.{uA, uM} A) :
    (P.baseChange f).M =
      (letI : Algebra A B := f.toAlgebra
       B ⊗[A] P.M) :=
  rfl

@[simp]
lemma baseChangeFunctor_obj (f : A →+* B)
    (P : FiniteProjectiveModule.{uA, uM} A) :
    (baseChangeFunctor f).obj P = P.baseChange f :=
  rfl

@[simp]
lemma baseChangeFunctor_map (f : A →+* B)
    {P Q : FiniteProjectiveModule.{uA, uM} A} (g : P ⟶ Q) :
    (baseChangeFunctor f).map g =
      (letI : Algebra A B := f.toAlgebra
       LinearMap.baseChange B g) :=
  rfl

/-- Scalar extension is additive on morphisms. -/
noncomputable instance baseChangeFunctorAdditive (f : A →+* B) :
    (baseChangeFunctor f).Additive where
  map_add := by
    intro P Q g h
    let : Algebra A B := f.toAlgebra
    exact LinearMap.baseChange_add g h

/-- Scalar extension along the identity ring homomorphism is naturally
isomorphic to the identity functor. -/
noncomputable def baseChangeIdIso (A : Type uA) [CommRing A] :
    baseChangeFunctor (RingHom.id A) ≅
      𝟭 (FiniteProjectiveModule.{uA, max uA uM} A) :=
  NatIso.ofComponents
    (fun P => isoOfLinearEquiv A (TensorProduct.lid A P.M))
    (fun {P Q} g => by
      apply LinearMap.ext
      intro x
      change (TensorProduct.lid A Q.M) (LinearMap.baseChange A g x) =
        (show P.M →ₗ[A] Q.M from g) (TensorProduct.lid A P.M x)
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a p => simp)

/-- Iterated scalar extension is naturally isomorphic to scalar extension along
the composite ring homomorphism. -/
noncomputable def baseChangeCompIso (f : A →+* B) (g : B →+* C) :
    (baseChangeFunctor f :
        FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A ⥤
          FiniteProjectiveModule.{uB, max uA (max uB (max uC uM))} B) ⋙
      (baseChangeFunctor g :
        FiniteProjectiveModule.{uB, max uA (max uB (max uC uM))} B ⥤
          FiniteProjectiveModule.{uC, max uA (max uB (max uC uM))} C) ≅
      (baseChangeFunctor (g.comp f) :
        FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A ⥤
          FiniteProjectiveModule.{uC, max uA (max uB (max uC uM))} C) :=
  NatIso.ofComponents
    (fun P => isoOfLinearEquiv C (baseChangeAssoc f g P.M))
    (fun {P Q} h => by
      let : Algebra A B := f.toAlgebra
      let : Algebra B C := g.toAlgebra
      let : Algebra A C := (g.comp f).toAlgebra
      change (baseChangeAssoc f g Q.M).toLinearMap.comp
          (LinearMap.baseChange C (LinearMap.baseChange B h)) =
        (LinearMap.baseChange C h).comp
          (baseChangeAssoc f g P.M).toLinearMap
      exact (baseChangeAssoc_naturality f g h).symm)

@[simp]
lemma baseChangeIdIso_hom (A : Type uA) [CommRing A]
    (P : FiniteProjectiveModule.{uA, max uA uM} A) :
    (baseChangeIdIso.{uA, uM} A).hom.app P =
      (TensorProduct.lid A P.M).toLinearMap :=
  rfl

@[simp]
lemma baseChangeIdIso_inv (A : Type uA) [CommRing A]
    (P : FiniteProjectiveModule.{uA, max uA uM} A) :
    (baseChangeIdIso.{uA, uM} A).inv.app P =
      (TensorProduct.lid A P.M).symm.toLinearMap :=
  rfl

@[simp]
lemma baseChangeCompIso_hom (f : A →+* B) (g : B →+* C)
    (P : FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A) :
    (baseChangeCompIso.{uA, uB, uC, uM} f g).hom.app P =
      (baseChangeAssoc f g P.M).toLinearMap :=
  rfl

@[simp]
lemma baseChangeCompIso_inv (f : A →+* B) (g : B →+* C)
    (P : FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A) :
    (baseChangeCompIso.{uA, uB, uC, uM} f g).inv.app P =
      (baseChangeAssoc f g P.M).symm.toLinearMap :=
  rfl

end FiniteProjectiveModule

namespace FiniteProjectiveModuleCat

variable (A : Type u) [CommRing A]

/-- Scalar extension of a finite projective module object along a ring homomorphism. -/
noncomputable def baseChange {B : Type w} [CommRing B] (f : A →+* B)
    (P : FiniteProjectiveModuleCat.{u, v} A) :
    FiniteProjectiveModuleCat.{w, max w v} B :=
  letI : Algebra A B := f.toAlgebra
  letI : Module.Projective B (B ⊗[A] P) :=
    baseChange_projective (R := A) (S := B) (P := P)
  of B (B ⊗[A] P)

end FiniteProjectiveModuleCat

end Novikov.LinearAlgebra
