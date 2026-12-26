module

import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.ModuleEqualizer -- shake: keep (flat equalizers)
import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.Projective.Basic -- shake: keep (forgetful functor)
import Novikov.LinearAlgebra.TensorHom -- shake: keep (semiring Hom comparison)
import Novikov.LinearAlgebra.Projective.HomBaseChange -- shake: keep (Hom naturality)
import Novikov.LinearAlgebra.Semilinear -- shake: keep (direct API dependency)
import Novikov.Topology.CanonicalModule -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Basic -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Category -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.BaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Dual -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.DoubleDual -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.DualBaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Constant -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.ConstantInternalHom -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.ConstantFullFaithful -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Real -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.RealFixedRing -- shake: keep (fixed coefficients)
import Novikov.Isocrystal.Abstract.RealConstant -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.RealConstantFunctor -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Basic -- shake: keep (direct API dependency)
import Novikov.Isocrystal.BaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Equiv -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Dual -- shake: keep (direct API dependency)
import Novikov.Isocrystal.DualBaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.BaseChangeCoherence -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Constant -- shake: keep (direct API dependency)
import Novikov.Isocrystal.ConstantBaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Field.Contraction -- shake: keep (contraction operator)
import Novikov.Isocrystal.Field.Eigenvector
import Novikov.Isocrystal.Injective -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Lattice -- shake: keep (direct API dependency)
import Novikov.Series.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Finite -- shake: keep (direct API dependency)
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Order.Northcott
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Module.End
import Novikov.Series.Exact -- shake: keep (direct API dependency)
import Novikov.Series.Functor -- shake: keep (exact functor)
import Novikov.Series.Map -- shake: keep (coefficient maps)
import Novikov.Series.Convolution -- shake: keep (convolution over additive monoids)
import Novikov.Series.Ring -- shake: keep (direct API dependency)
import Novikov.Series.OneVar -- shake: keep (direct API dependency)
import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Field -- shake: keep (direct API dependency)
import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
import Novikov.Series.Module -- shake: keep (direct API dependency)
import Novikov.Series.Module.BaseChange -- shake: keep (base-change equivalence)
import Novikov.Series.Module.Compatibility -- shake: keep (coefficient base change)
import Novikov.Series.Product

/-!
# Foundational API smoke tests

Compile examples of finite projective modules, series and isocrystals without unfolding
internal representations. See `SubstitutionSmoke.lean` for variable and exponent changes,
`OneVarSmoke.lean` for scalar exponents, and `DescentSmoke.lean` for the descent interfaces.
-/

namespace Novikov

section Modules

open LinearAlgebra Novikov.Topology TensorProduct

variable {R S M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]

example [CommRing S] [Algebra R S] [Module.Projective R M] :
    Module.Projective S (S ⊗[R] M) :=
  inferInstance

example [TopologicalSpace R] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    canonicalTopology R M = TopologicalSpace.induced e (canonicalTopology R N) :=
  canonicalTopology_linearEquiv e

example [AddCommGroup N] [Module R N] [Module.Flat R M]
    (i F : N →ₗ[R] N) (h : Function.Exact i (LinearMap.id - F : N →ₗ[R] N))
    (x : N ⊗[R] M) : F.rTensor M x = x ↔ ∃ y, i.rTensor M y = x :=
  rTensor_fixed_iff i F h M x

example [AddCommGroup N] [Module R N] [AddCommGroup S] [Module R S] [Module.Flat R M]
    (f : R →ₗ[R] S) (g : S →ₗ[R] N) (h : Function.Exact f g) (x : S ⊗[R] M) :
    g.rTensor M x = 0 ↔ ∃ m, f 1 ⊗ₜ[R] m = x :=
  Module.Flat.rTensor_exact_mk M h x

end Modules

section FiniteProjectiveModules

open CategoryTheory LinearAlgebra

variable {A : Type*} [CommRing A]
variable (P Q T : FiniteProjectiveModule A)

noncomputable example (e : P.M ≃ₗ[A] Q.M) : P ≅ Q :=
  FiniteProjectiveModule.isoOfLinearEquiv A e
example (e : P.M ≃ₗ[A] Q.M) :
    (FiniteProjectiveModule.isoOfLinearEquiv A e).hom = e.toLinearMap := by
  simp
example (e : P.M ≃ₗ[A] Q.M) :
    FiniteProjectiveModule.isoToLinearEquiv A
        (FiniteProjectiveModule.isoOfLinearEquiv A e) = e := by
  simp
example (i : P ≅ Q) :
    FiniteProjectiveModule.isoOfLinearEquiv A
        (FiniteProjectiveModule.isoToLinearEquiv A i) = i := by
  simp
example : Preadditive (FiniteProjectiveModule A) :=
  inferInstance
example : (FiniteProjectiveModule.toModuleCat A).Full := inferInstance
example : (FiniteProjectiveModule.toModuleCat A).Faithful := inferInstance
example : (FiniteProjectiveModule.toModuleCat A).Additive := inferInstance
example (f : P ⟶ Q) : ((FiniteProjectiveModule.toModuleCat A).map f).hom = f := rfl
example (f : ModuleCat.of A P.M ⟶ ModuleCat.of A Q.M) :
    (FiniteProjectiveModule.fullyFaithfulToModuleCat A).preimage (X := P) (Y := Q) f = f.hom :=
  rfl
example (f g : P ⟶ Q) (h : Q ⟶ T) :
    (f + g) ≫ h = f ≫ h + g ≫ h := by
  simp
example (f : P ⟶ Q) (g h : Q ⟶ T) :
    f ≫ (g + h) = f ≫ g + f ≫ h := by
  rw [Preadditive.comp_add]

end FiniteProjectiveModules

section FiniteProjectiveBaseChange

open CategoryTheory LinearAlgebra TensorProduct

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable (P Q : FiniteProjectiveModule.{u, u} A)

noncomputable example (f : A →+* B) :
    FiniteProjectiveModule.{u, u} A ⥤ FiniteProjectiveModule.{u, u} B :=
  FiniteProjectiveModule.baseChangeFunctor f
example (f : A →+* B) :
    (FiniteProjectiveModule.baseChangeFunctor f).Additive :=
  inferInstance
example (f : A →+* B) :
    (FiniteProjectiveModule.baseChangeFunctor f).obj P = P.baseChange f := by
  simp
example (f : A →+* B) :
    (P.baseChange f).M =
      (letI : Algebra A B := f.toAlgebra
       B ⊗[A] P.M) :=
  FiniteProjectiveModule.baseChange_M f P
example (f : A →+* B) (h : P ⟶ Q) :
    (FiniteProjectiveModule.baseChangeFunctor f).map h =
      (letI : Algebra A B := f.toAlgebra
       LinearMap.baseChange B h) := by
  simp
  rfl
example (f : A →+* B) (h : P ⟶ Q) (b : B) (p : P.M) :
    (letI : Algebra A B := f.toAlgebra
     (show ((FiniteProjectiveModule.baseChangeFunctor f).obj P).M →ₗ[B]
         ((FiniteProjectiveModule.baseChangeFunctor f).obj Q).M from
       (FiniteProjectiveModule.baseChangeFunctor f).map h) (b ⊗ₜ[A] p)) =
      (letI : Algebra A B := f.toAlgebra
       b ⊗ₜ[A] (show P.M →ₗ[A] Q.M from h) p) := by
  let : Algebra A B := f.toAlgebra
  exact LinearMap.baseChange_tmul h b p
noncomputable example : P.baseChange (RingHom.id A) ≅ P :=
  (FiniteProjectiveModule.baseChangeIdIso A).app P
example :
    (FiniteProjectiveModule.baseChangeIdIso A).hom.app P =
      (TensorProduct.lid A P.M).toLinearMap := by
  simp
  rfl
noncomputable example (f : A →+* B) (g : B →+* C) :
    (P.baseChange f).baseChange g ≅ P.baseChange (g.comp f) :=
  (FiniteProjectiveModule.baseChangeCompIso f g).app P
example (f : A →+* B) (g : B →+* C) :
    (FiniteProjectiveModule.baseChangeCompIso f g).hom.app P =
      (baseChangeAssoc f g P.M).toLinearMap := by
  simp
  rfl

end FiniteProjectiveBaseChange

section StandardBaseChangeBridges

open LinearAlgebra
open scoped ChangeOfRings

variable {A B C M N : Type*}
variable [CommRing A] [CommRing B] [CommRing C]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

example (f : A →+* B) (φ : M →ₗ[A] N) :
    LinearAlgebra.baseChangeMap f φ =
      (letI : Algebra A B := f.toAlgebra
       LinearMap.baseChange B φ) :=
  baseChangeMap_eq_baseChange f φ
example [Algebra A B] [Algebra A C] (f : B →ₐ[A] C) :
    algebraTensorMap f M = f.toLinearMap.rTensor M :=
  algebraTensorMap_eq_rTensor f M
example (f : A →+* B) (g : B →+* C) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    letI : IsScalarTower A B C :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := C) (fun _ => rfl)
    baseChangeAssoc f g M =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M :=
  baseChangeAssoc_eq_cancelBaseChange f g M

-- The target keeps its given A-algebra, even when its scalar action is not definitionally
-- the one induced by the composite. The inverse still inserts a unit tensor by definition.
example [Algebra A C] (f : A →+* B) (g : B →+* C) (h : g.comp f = algebraMap A C)
    (c : C) (m : M) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    (baseChangeAssocToAlgebra f g h M).symm (c ⊗ₜ[A] m) = c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) := rfl

example [Algebra A B] (b : B) (m : M) :
    baseChangeAlongAlgebraMapEquiv A B M (letI := (algebraMap A B).toAlgebra; b ⊗ₜ[A] m) =
      b ⊗ₜ[A] m := by
  simp

example [Algebra A B] (b : B) (m : M) :
    (baseChangeAlongAlgebraMapEquiv A B M).symm (b ⊗ₜ[A] m) =
      (letI := (algebraMap A B).toAlgebra; b ⊗ₜ[A] m) := by
  simp

-- Both ring maps can differ from the ambient algebra map. No A-action on P is needed.
example [Algebra A B] (f g : A →+* B) (u : M →ₗ[A] N) (b : B) (m : M) :
    (LinearAlgebra.baseChangeMap f u (b ⊗ₜ[A,f] m), baseChangeUnit g (u m)) =
      (b ⊗ₜ[A,f] u m, (1 : B) ⊗ₜ[A,g] u m) := by
  simp [baseChangeUnit_apply]

example {P : Type*} [AddCommGroup P] [Module B P] (f : A →+* B) (u : M →ₛₗ[f] P)
    (b : B) (m : M) : baseChangeHomEquiv f u (b ⊗ₜ[A,f] m) = b • u m := by
  simp

example {P : Type*} [AddCommGroup P] [Module B P] (f : A →+* B)
    (u : M →ₛₗ[f] P) (v : baseChangeAlong f M →ₗ[B] P)
    (h : ∀ m, u m = v (baseChangeUnit f m)) : baseChangeHomEquiv f u = v := by
  apply baseChange_ext f
  simpa using h

-- No module structure over A or B is needed on the target.
example {P : Type*} [AddCommGroup P] [Module C P] (f : A →+* B) (g : B →+* C)
    (u v : baseChangeAlong g (baseChangeAlong f M) →ₗ[C] P)
    (h : letI := f.toAlgebra
         letI := g.toAlgebra
         ∀ m : M, u (1 ⊗ₜ[B] (1 ⊗ₜ[A] m)) = v (1 ⊗ₜ[B] (1 ⊗ₜ[A] m))) :
    u = v :=
  baseChange_ext₂ f g h

example (S : Type*) [CommRing S] [Algebra A S] :
    homBaseChangeMap (R := A) (M := M) (N := N) S =
      LinearMap.tensorProduct A S M N :=
  homBaseChangeMap_eq_tensorProduct S
example (f : A →+* B) (φ : M →ₗ[A] N) (b : B) (m : M) :
    LinearAlgebra.baseChangeMap f φ
        (letI : Algebra A B := f.toAlgebra
         b ⊗ₜ[A] m) =
      (letI : Algebra A B := f.toAlgebra
       b ⊗ₜ[A] φ m) :=
  baseChangeMap_tmul f φ b m
example [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
    (b : B) (m : M) :
    algebraTensorMap f M (b ⊗ₜ[A] m) = f b ⊗ₜ[A] m :=
  algebraTensorMap_tmul f M b m
example (f : A →+* B) (g : B →+* C) (c : C) (b : B) (m : M) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    baseChangeAssoc f g M (c ⊗ₜ[B] (b ⊗ₜ[A] m)) =
      (b • c) ⊗ₜ[A] m :=
  baseChangeAssoc_tmul f g c b m
example (f : A →+* B) (g : B →+* C) (c : C) (m : M) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    (baseChangeAssoc f g M).symm (c ⊗ₜ[A] m) =
      c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) :=
  baseChangeAssoc_symm_tmul f g c m
example (S : Type*) [CommRing S] [Algebra A S]
    (s : S) (φ : M →ₗ[A] N) :
    homBaseChangeMap (R := A) (M := M) (N := N) S (s ⊗ₜ[A] φ) =
      s • LinearMap.baseChange S φ :=
  homBaseChangeMap_tmul S s φ
example (S : Type*) [CommRing S] [Algebra A S]
    (s : S) (φ : A →ₗ[A] A) :
    homBaseChangeEquiv (R := A) (M := A) (N := A) S (s ⊗ₜ[A] φ) =
      s • LinearMap.baseChange S φ :=
  homBaseChangeEquiv_tmul S s φ

end StandardBaseChangeBridges

section SemiringBaseChange

open TensorProduct TensorProduct.AlgebraTensorModule

example (R S M N : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommMonoid N] [Module R N] : Function.Bijective (LinearMap.tensorProduct R S M N) :=
  LinearMap.tensorProduct_bijective_of_finite_projective R S M N

example (A B C D M : Type*) [CommSemiring A] [CommSemiring B] [CommSemiring C] [Semiring D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B C] [Algebra B D] [Algebra C D]
    [IsScalarTower A B C] [IsScalarTower A B D] [IsScalarTower A C D] [IsScalarTower B C D]
    [AddCommMonoid M] [Module A M] :
    (LinearEquiv.baseChange C D _ _ (cancelBaseChange A B C C M)).trans
        (cancelBaseChange A C D D M) =
      (cancelBaseChange B C D D (B ⊗[A] M)).trans (cancelBaseChange A B D D M) :=
  cancelBaseChange_trans A B C D M

end SemiringBaseChange

section GenericHomBaseChangeNaturality

open LinearAlgebra TensorProduct

variable {R S M N P : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

example [Module.Finite R N] : Module.Finite R (M →ₗ[R] N) := inferInstance
example [Module.Projective R N] : Module.Projective R (M →ₗ[R] N) := inferInstance

example : Function.Bijective (homBaseChangeMap (R := R) (M := M) (N := N) S) :=
  homBaseChange_bijective S

example (s t : S) (f : M →ₗ[R] N) (m : M) :
    homBaseChangeEquiv S (s ⊗ₜ[R] f) (t ⊗ₜ[R] m) = s • (t ⊗ₜ[R] f m) :=
  homBaseChangeEquiv_apply_tmul s f t m

-- The intermediate module `N` and the target `P` are arbitrary.
example (f : M →ₗ[R] N) (g : N →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] P)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R P (g.comp f)).baseChange S x) =
      (homBaseChangeEquiv S x ∘ₗ g.baseChange S) ∘ₗ f.baseChange S :=
  homBaseChangeEquiv_precomp_comp f g x

example (f : M →ₗ[R] M) (g : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S
        (((LinearMap.llcomp R M N P g).comp (LinearMap.lcomp R N f)).baseChange S x) =
      (g.baseChange S).comp ((homBaseChangeEquiv S x).comp (f.baseChange S)) :=
  homBaseChangeEquiv_internalHomMap f g x

-- Older clients can still use the explicit linear maps rather than `lcomp` and `llcomp`.
example [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : N →ₗ[R] P => g.comp f
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (N →ₗ[R] P) →ₗ[R] (M →ₗ[R] P))) x) =
    (homBaseChangeEquiv (R := R) (M := N) (N := P) S x) ∘ₗ
      LinearMap.baseChange S f := by
  rw [homBaseChangeEquiv_precomp f x]
example (f : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : M →ₗ[R] N => f.comp g
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] P))) x) =
    LinearMap.baseChange S f ∘ₗ
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) := by
  rw [homBaseChangeEquiv_postcomp f x]

end GenericHomBaseChangeNaturality

section SemilinearCompatibility

open LinearAlgebra

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {σR : R ≃+* R} {σS : S ≃+* S} {σT : T ≃+* T}
variable {f : R →+* S} {g : S →+* T}

example (h : RingEquivFixes σS f) (r : R) : σS (f r) = f r :=
  h.apply r
example (h : RingEquivFixes σS f) :
    RingEquivFixes (σS.trans σS.symm) (f.comp (RingHom.id R)) :=
  (h.trans h.symm).comp (RingHom.id R)
example : RingEquivFixes (RingEquiv.refl S) f :=
  RingEquivFixes.refl f
example (h : RingEquivIntertwines σR σS f) (r : R) :
    σS (f r) = f (σR r) :=
  h.apply r
example (hf : RingEquivIntertwines σR σS f)
    (hg : RingEquivIntertwines σS σT g) :
    RingEquivIntertwines σR σT (g.comp f) :=
  hg.comp hf
example (h : RingEquivIntertwines σR σS f) :
    RingEquivIntertwines (σR.trans σR.symm) (σS.trans σS.symm) f :=
  h.trans h.symm
example : RingEquivIntertwines (RingEquiv.refl R) (RingEquiv.refl S) f :=
  RingEquivIntertwines.refl f
example : RingEquivIntertwines σR σR (RingHom.id R) :=
  RingEquivIntertwines.id σR

end SemilinearCompatibility

section RingsWithAutomorphism

open Isocrystal.Abstract LinearAlgebra

universe u v w x u₀ v₀ w₀ x₀

variable {C : RingWithAut.{u}} {D : RingWithAut.{v}}
  {E : RingWithAut.{w}} {X : RingWithAut.{x}}
example (C : RingWithAut.{u}) : CommRing C.R := inferInstance
example (R : Type u) [CommRing R] :
    (RingWithAut.trivial R).σ = RingEquiv.refl R := rfl
example (F : RingWithAut.Hom C D) (r : C.R) :
    D.σ (F.toRingHom r) = F.toRingHom (C.σ r) :=
  F.intertwines_apply r
example (G : RingWithAut.Hom D E) (F : RingWithAut.Hom C D) :
    (G.comp F).toRingHom = G.toRingHom.comp F.toRingHom := by
  simp
example (F : RingWithAut.Hom C D) :
    (RingWithAut.Hom.id D).comp F = F ∧
      F.comp (RingWithAut.Hom.id C) = F := by
  simp
example (H : RingWithAut.Hom E X) (G : RingWithAut.Hom D E)
    (F : RingWithAut.Hom C D) :
    (H.comp G).comp F = H.comp (G.comp F) :=
  RingWithAut.Hom.comp_assoc H G F

variable {E₁ : ExtendedRingWithAut.{u, u₀}}
  {E₂ : ExtendedRingWithAut.{v, v₀}}
  {E₃ : ExtendedRingWithAut.{w, w₀}}
  {E₄ : ExtendedRingWithAut.{x, x₀}}
example (E : ExtendedRingWithAut.{u, u₀}) : CommRing E.R₀ := inferInstance
example (F : ExtendedRingWithAut.Hom E₁ E₂) (r : E₁.R₀) :
    F.toRingWithAutHom.toRingHom (E₁.ι r) = E₂.ι (F.toRingHom₀ r) :=
  F.comm_ι_apply r
example (G : ExtendedRingWithAut.Hom E₂ E₃)
    (F : ExtendedRingWithAut.Hom E₁ E₂) :
    (G.comp F).toRingWithAutHom =
        G.toRingWithAutHom.comp F.toRingWithAutHom ∧
      (G.comp F).toRingHom₀ = G.toRingHom₀.comp F.toRingHom₀ := by
  simp
example (F : ExtendedRingWithAut.Hom E₁ E₂) :
    (ExtendedRingWithAut.Hom.id E₂).comp F = F ∧
      F.comp (ExtendedRingWithAut.Hom.id E₁) = F := by
  simp
example (K : ExtendedRingWithAut.Hom E₃ E₄)
    (G : ExtendedRingWithAut.Hom E₂ E₃)
    (F : ExtendedRingWithAut.Hom E₁ E₂) :
    (K.comp G).comp F = K.comp (G.comp F) :=
  ExtendedRingWithAut.Hom.comp_assoc K G F

end RingsWithAutomorphism

section AbstractSemilinearModules

open CategoryTheory Isocrystal.Abstract LinearAlgebra

universe u v

variable {C : RingWithAut.{u}}
  {M N P : SemilinearModule.{u, v} C}
example (M : SemilinearModule.{u, v} C) : AddCommGroup M.M := inferInstance
example : SemilinearModule.mk M.toFiniteProjectiveModule M.semilinearAut = M := rfl
example : (M.internalHom N).toFiniteProjectiveModule =
    M.toFiniteProjectiveModule.homModule N.toFiniteProjectiveModule := rfl
example : (M.internalHom N).semilinearAut = M.semilinearAut.arrowCongr N.semilinearAut := rfl
example (f : SemilinearModule.Hom M N) (x : M.M) :
    f x = f.toLinearMap x := rfl
example (f : SemilinearModule.Hom M N) (x : M.M) :
    N.semilinearAut (f x) = f (M.semilinearAut x) :=
  f.commute_apply x
noncomputable example : Category (SemilinearModule.{u, v} C) := inferInstance
noncomputable example : Preadditive (SemilinearModule.{u, v} C) := inferInstance
noncomputable example (f : M ⟶ N) (x : M.M) :
    f x = f.toLinearMap x := rfl
noncomputable example (f : M ⟶ N) (x : M.M) :
    N.semilinearAut (f x) = f (M.semilinearAut x) :=
  SemilinearModule.Hom.commute_apply f x
noncomputable example :
    (𝟙 M : SemilinearModule.Hom M M).toLinearMap = LinearMap.id := by
  simp
noncomputable example (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  simp
noncomputable example (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by
  simp
noncomputable example (f g : M ⟶ N) (h : N ⟶ P) :
    (f + g) ≫ h = f ≫ h + g ≫ h := by
  simp
noncomputable example (f : M ⟶ N) (g h : N ⟶ P) :
    f ≫ (g + h) = f ≫ g + f ≫ h := by
  rw [Preadditive.comp_add]

end AbstractSemilinearModules

section AbstractSemilinearBaseChange

open CategoryTheory TensorProduct Isocrystal.Abstract LinearAlgebra

universe u v w x

variable {C : RingWithAut.{u}} {D : RingWithAut.{v}}
  (F : RingWithAut.Hom C D)
  {M N : SemilinearModule.{u, w} C}
example (M : SemilinearModule.{u, w} C) :
    (M.baseChange F).M =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.R ⊗[C.R] M.M) :=
  SemilinearModule.baseChange_M F M
example : (M.baseChange F).toFiniteProjectiveModule =
    M.toFiniteProjectiveModule.baseChange F.toRingHom := rfl
example (M : SemilinearModule.{u, w} C) (d : D.R) (m : M.M) :
    (M.baseChange F).semilinearAut
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         d ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.σ d ⊗ₜ[C.R] M.semilinearAut m) :=
  SemilinearModule.baseChange_semilinearAut_tmul F M d m
noncomputable example (φ : M ⟶ N) :
    (φ.baseChange F).toLinearMap =
      Novikov.LinearAlgebra.baseChangeMap F.toRingHom φ.toLinearMap := by
  simp
  rfl
noncomputable example (φ : M ⟶ N) (d : D.R) (m : M.M) :
    φ.baseChange F
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         d ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       d ⊗ₜ[C.R] φ m) := by
  simp
  rfl
noncomputable example :
    (SemilinearModule.baseChangeFunctor F).Additive := inferInstance
noncomputable example (φ : M ⟶ N) :
    (SemilinearModule.baseChangeFunctor F).map φ = φ.baseChange F := by
  simp
noncomputable example (C : RingWithAut.{u})
    (M : SemilinearModule.{u, max u w} C) (c : C.R) (m : M.M) :
    SemilinearModule.baseChangeIdLinearEquiv M
        (letI : Algebra C.R C.R := (RingHom.id C.R).toAlgebra
         c ⊗ₜ[C.R] m) = c • m :=
  SemilinearModule.baseChangeIdLinearEquiv_tmul M c m
noncomputable example (C : RingWithAut.{u})
    (M : SemilinearModule.{u, max u w} C) :
    ((SemilinearModule.baseChangeIdIso C).hom.app M).toLinearMap =
      (SemilinearModule.baseChangeIdLinearEquiv M).toLinearMap :=
  SemilinearModule.baseChangeIdIso_hom C M

variable {E : RingWithAut.{w}}
  (G : RingWithAut.Hom D E)
  (P : SemilinearModule.{u, max u (max v (max w x))} C)
noncomputable example (e : E.R) (d : D.R) (p : P.M) :
    SemilinearModule.baseChangeCompLinearEquiv F G P
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         letI : Algebra D.R E.R := G.toRingHom.toAlgebra
         e ⊗ₜ[D.R] (d ⊗ₜ[C.R] p)) =
      (letI : Algebra D.R E.R := G.toRingHom.toAlgebra
       letI : Algebra C.R E.R := (G.toRingHom.comp F.toRingHom).toAlgebra
       (d • e) ⊗ₜ[C.R] p) := by
  simp
  rfl
noncomputable example :
    ((SemilinearModule.baseChangeCompIso F G).hom.app P).toLinearMap =
      (SemilinearModule.baseChangeCompLinearEquiv F G P).toLinearMap :=
  SemilinearModule.baseChangeCompIso_hom F G P

noncomputable example (I : RingWithAut.Hom C C) (h : I.toRingHom = RingHom.id C.R)
    (X : SemilinearModule.{u, max u w} C) : X.baseChange I ≅ X :=
  (SemilinearModule.baseChangeIdIsoOfEq I h).app X

example (H : RingWithAut.Hom C E) (h : G.toRingHom.comp F.toRingHom = H.toRingHom) :
    ((SemilinearModule.baseChangeCompIsoOfEq F G H h).hom.app P).toLinearMap =
      (baseChangeAssocOfEq F.toRingHom G.toRingHom h P.M).toLinearMap := rfl

end AbstractSemilinearBaseChange

section AbstractSemilinearDuality

open CategoryTheory Isocrystal.Abstract

universe u v w

variable {C : RingWithAut.{u}}
  {M : SemilinearModule.{u, v} C} {N : SemilinearModule.{u, w} C}
example : (SemilinearModule.internalHom M N).M = (M.M →ₗ[C.R] N.M) :=
  SemilinearModule.internalHom_M M N
example (f : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N.M from
      (SemilinearModule.internalHom M N).semilinearAut f) x =
      N.semilinearAut (f (M.semilinearAut.symm x)) :=
  SemilinearModule.internalHom_semilinearAut_apply M N f x
example (f : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N.M from
      (SemilinearModule.internalHom M N).semilinearAut.symm f) x =
      N.semilinearAut.symm (f (M.semilinearAut x)) :=
  SemilinearModule.internalHom_semilinearAut_symm_apply M N f x

variable {M' M₁ N₁ N' : SemilinearModule.{u, v} C}

noncomputable example (f : M' ⟶ M₁) (g : N₁ ⟶ N')
    (h : M₁.M →ₗ[C.R] N₁.M) (x : M'.M) :
    (show M'.M →ₗ[C.R] N'.M from
      SemilinearModule.Hom.internalHomMap f g h) x = g (h (f x)) :=
  SemilinearModule.Hom.internalHomMap_apply f g h x
noncomputable example (f : M' ⟶ M₁)
    (h : M₁.M →ₗ[C.R] N₁.M) (x : M'.M) :
    (show M'.M →ₗ[C.R] N₁.M from
      SemilinearModule.Hom.internalHomPrecomp f N₁ h) x = h (f x) :=
  SemilinearModule.Hom.internalHomPrecomp_apply f N₁ h x
noncomputable example (g : N₁ ⟶ N')
    (h : M₁.M →ₗ[C.R] N₁.M) (x : M₁.M) :
    (show M₁.M →ₗ[C.R] N'.M from
      SemilinearModule.Hom.internalHomPostcomp M₁ g h) x = g (h x) :=
  SemilinearModule.Hom.internalHomPostcomp_apply M₁ g h x
noncomputable example (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ × SemilinearModule.{u, v} C ⥤
      SemilinearModule.{u, v} C :=
  SemilinearModule.internalHomFunctor C
example : M.dual.M = Module.Dual C.R M.M :=
  SemilinearModule.dual_M M
example (f : Module.Dual C.R M.M) (x : M.M) :
    (show Module.Dual C.R M.M from M.dual.semilinearAut f) x =
      C.σ (f (M.semilinearAut.symm x)) :=
  SemilinearModule.dual_semilinearAut_apply M f x
example (f : Module.Dual C.R M.M) (x : M.M) :
    (show Module.Dual C.R M.M from M.dual.semilinearAut.symm f) x =
      C.σ.symm (f (M.semilinearAut x)) :=
  SemilinearModule.dual_semilinearAut_symm_apply M f x
noncomputable example {P Q : SemilinearModule.{u, v} C} (f : P ⟶ Q)
    (g : Module.Dual C.R Q.M) (x : P.M) :
    (show Module.Dual C.R P.M from f.dual g) x = g (f x) :=
  SemilinearModule.Hom.dual_apply f g x
noncomputable example (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ ⥤
      SemilinearModule.{u, max u v} C :=
  SemilinearModule.dualFunctor C
noncomputable example (C : RingWithAut.{u}) :
    (SemilinearModule.dualFunctor C :
      (SemilinearModule.{u, v} C)ᵒᵖ ⥤
        SemilinearModule.{u, max u v} C).Additive :=
  inferInstance
noncomputable example (P : SemilinearModule.{u, max u v} C) :
    P ≅ P.dual.dual :=
  SemilinearModule.doubleDualIso P
noncomputable example {D : RingWithAut.{w}} (F : RingWithAut.Hom C D)
    (P Q : SemilinearModule.{u, max u (max v w)} C) : True := by
  let _ := SemilinearModule.baseChangeInternalHomIso.{u, v, w} F P Q
  let _ := SemilinearModule.baseChangeDualIso.{u, v, w} F P
  trivial

end AbstractSemilinearDuality

section AbstractSemilinearConstants

open CategoryTheory Isocrystal.Abstract LinearAlgebra TensorProduct

universe u u₀ v

variable (E : ExtendedRingWithAut.{u, u₀})
  {P Q : FiniteProjectiveModule.{u₀, v} E.R₀}
example (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModule E P).M =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.R ⊗[E.R₀] P.M) :=
  constantSemilinearModule_M E P
example (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (p : P.M) :
    (constantSemilinearModule E P).semilinearAut
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.σ r ⊗ₜ[E.R₀] p) :=
  constantSemilinearModule_semilinearAut_tmul E P r p
example (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (p : P.M) :
    (constantSemilinearModule E P).semilinearAut.symm
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.σ.symm r ⊗ₜ[E.R₀] p) :=
  constantSemilinearModule_semilinearAut_symm_tmul E P r p
noncomputable example (f : P ⟶ Q) :
    (constantSemilinearModuleMap E f).toLinearMap =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       LinearMap.baseChange E.R f) := by
  simp
  rfl
noncomputable example (f : P ⟶ Q) (r : E.R) (p : P.M) :
    constantSemilinearModuleMap E f
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r ⊗ₜ[E.R₀] (show P.M →ₗ[E.R₀] Q.M from f) p) := by
  simp
  rfl
example (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleFunctor E).obj P =
      constantSemilinearModule E P :=
  constantSemilinearModuleFunctor_obj E P
noncomputable example (f : P ⟶ Q) :
    (constantSemilinearModuleFunctor E).map f =
      constantSemilinearModuleMap E f := by
  simp
  rfl
noncomputable example :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).Additive :=
  inferInstance
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModule E (P.homModule Q)).M ≃ₗ[E.R]
      (SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q)).M :=
  constantSemilinearModuleInternalHomLinearEquiv E P Q
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (f : P.M →ₗ[E.R₀] Q.M) :
    constantSemilinearModuleInternalHomLinearEquiv E P Q
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r • LinearMap.baseChange E.R f) := by
  simp
  rfl
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    constantSemilinearModule E (P.homModule Q) ≅
      SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q) :=
  constantSemilinearModuleInternalHomIso E P Q
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleInternalHomIso E P Q).hom.toLinearMap =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).toLinearMap := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleInternalHomIso E P Q).inv.toLinearMap =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).symm.toLinearMap := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E (P.homModule Q)).M) :
    (constantSemilinearModuleInternalHomIso E P Q).hom x =
      constantSemilinearModuleInternalHomLinearEquiv E P Q x := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (f : (SemilinearModule.internalHom (constantSemilinearModule E P)
      (constantSemilinearModule E Q)).M) :
    (constantSemilinearModuleInternalHomIso E P Q).inv f =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).symm f := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (f : P.M →ₗ[E.R₀] Q.M) :
    (constantSemilinearModuleInternalHomIso E P Q).hom
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r • LinearMap.baseChange E.R f) :=
  constantSemilinearModuleInternalHomIso_hom_tmul E P Q r f

variable [Algebra E.R₀ E.R] (ha : algebraMap E.R₀ E.R = E.ι)

example (f : P ⟶ Q) :
    ((constantSemilinearModuleFunctorOfAlgebra E ha).map f).toLinearMap =
      LinearMap.baseChange E.R f := rfl

noncomputable example (hE : E.IsFixedRing) :
    (constantSemilinearModuleFunctorOfAlgebra E ha :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful :=
  constantSemilinearModuleFunctorOfAlgebra.fullyFaithful E ha hE

end AbstractSemilinearConstants

section AbstractSemilinearConstantFullFaithfulness

open CategoryTheory Isocrystal.Abstract LinearAlgebra TensorProduct

universe u u₀ v

variable (E : ExtendedRingWithAut.{u, u₀})

example : E.fixedRing =
    E.σ.toRingHom.eqLocus (RingHom.id E.R) :=
  rfl
example : E.R₀ →+* E.fixedRing :=
  E.fixedRingMap
example (r : E.R₀) : (E.fixedRingMap r : E.R) = E.ι r := by
  simp
example : E.IsFixedRing ↔ Function.Bijective E.fixedRingMap :=
  Iff.rfl
example : E.fixedRing.toAddSubgroup =
    AddMonoidHom.ker
      (AddMonoidHom.id E.R - E.σ.toAddEquiv.toAddMonoidHom) :=
  E.fixedRing_toAddSubgroup_eq_ker

variable (hE : E.IsFixedRing)

example : Function.Injective E.ι :=
  hE.injective_ι
example {r : E.R} (hr : E.σ r = r) :
    ∃ a : E.R₀, r = E.ι a :=
  hE.exists_eq_ι hr
example (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E P).M) :
    (constantSemilinearModule E P).semilinearAut x = x ↔
      ∃ p : P.M,
        x = (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
          (1 : E.R) ⊗ₜ[E.R₀] p) :=
  constantSemilinearModule_fixed_iff E hE P x
noncomputable example :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful :=
  constantSemilinearModuleFunctor.fullyFaithful E hE

end AbstractSemilinearConstantFullFaithfulness

section RealNovikovSemilinearSpecialization

open CategoryTheory Isocrystal.Abstract LinearAlgebra TensorProduct

universe u v w

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]

noncomputable example : RingWithAut.{u} :=
  realNovikovRingWithAut (Λ := Λ) A
noncomputable example : ExtendedRingWithAut.{u, u} :=
  realNovikovExtendedRingWithAut (Λ := Λ) A
example : (realNovikovExtendedRingWithAut (Λ := Λ) A).IsFixedRing :=
  realNovikovExtendedRingWithAut_isFixedRing A

variable {B : Type v} [CommRing B]

noncomputable example (f : A →+* B) :
    RingWithAut.Hom (realNovikovRingWithAut (Λ := Λ) A)
      (realNovikovRingWithAut (Λ := Λ) B) :=
  realNovikovRingWithAutHom f
example (f : A →+* B) :
    (realNovikovRingWithAutHom (Λ := Λ) f).toRingHom =
      mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f := by
  simp

variable (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A)

-- Objects and morphisms work with the abstract API without any conversion.
example : NovikovIsocrystal.{u, v} (Λ := Λ) A =
    SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) := rfl
example (f : M ⟶ N) : SemilinearModule.Hom M N := f
example (f : A →+* B) : baseChange f M =
    SemilinearModule.baseChange (realNovikovRingWithAutHom f) M := rfl
example : M.dual = SemilinearModule.dual M := rfl
example : M.internalHom N = SemilinearModule.internalHom M N := rfl

example : M.toSemilinearModule.toNovikovIsocrystal = M := by
  simp
example : (M.internalHom N).toSemilinearModule =
    SemilinearModule.internalHom M.toSemilinearModule N.toSemilinearModule :=
  NovikovIsocrystal.toSemilinearModule_internalHom M N
example : M.dual.toSemilinearModule =
    SemilinearModule.dual M.toSemilinearModule :=
  NovikovIsocrystal.toSemilinearModule_dual M
noncomputable example :
    NovikovIsocrystal.{u, v} (Λ := Λ) A ≌
      SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) :=
  NovikovIsocrystal.semilinearModuleEquivalence A
example (f : A →+* B) (M₀ : NovikovIsocrystal.{u, w} (Λ := Λ) A) :
    (baseChange f M₀).toSemilinearModule =
      SemilinearModule.baseChange (realNovikovRingWithAutHom f)
        M₀.toSemilinearModule :=
  NovikovIsocrystal.toSemilinearModule_baseChange f M₀
example (f : A →+* B) (g : M ⟶ N) : (baseChangeMap f g).toLinearMap =
    LinearAlgebra.baseChangeMap (mapRingHom f) g.toLinearMap :=
  NovikovIsocrystal.baseChangeMap_toLinearMap f g
example (f : A →+* B) (g : M ⟶ N) (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    baseChangeMap f g (b ⊗ₜ[RealNovikovSeries A] m) =
      b ⊗ₜ[RealNovikovSeries A] g m :=
  NovikovIsocrystal.baseChangeMap_tmul f g b m
example (f : A →+* B) (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    (baseChange f M).frobeniusEquiv (b ⊗ₜ[RealNovikovSeries A] m) =
      frobeniusRingHom (Λ := Λ) b ⊗ₜ[RealNovikovSeries A] M.frobeniusEquiv m :=
  NovikovIsocrystal.baseChange_frobeniusEquiv_tmul f M b m
noncomputable example (f : A →+* B) (g h : M ⟶ N) :
    (baseChangeFunctor f).map (g + h) =
      (baseChangeFunctor f).map g + (baseChangeFunctor f).map h := by
  simp
noncomputable example (f : A →+* B) :
    baseChangeFunctor (Λ := Λ) f ⋙
        NovikovIsocrystal.toSemilinearModuleFunctor (Λ := Λ) B ≅
      NovikovIsocrystal.toSemilinearModuleFunctor (Λ := Λ) A ⋙
        SemilinearModule.baseChangeFunctor (realNovikovRingWithAutHom f) :=
  NovikovIsocrystal.baseChangeToSemilinearModuleIso f
noncomputable example :
    baseChangeFunctor (Λ := Λ) (RingHom.id A) ≅
      𝟭 (NovikovIsocrystal.{u, max u w} (Λ := Λ) A) :=
  NovikovIsocrystal.baseChangeIdIso A
noncomputable example {C : Type w} [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    (baseChangeFunctor f :
        NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A ⥤
          NovikovIsocrystal.{v, max u (max v w)} (Λ := Λ) B) ⋙
      (baseChangeFunctor g :
        NovikovIsocrystal.{v, max u (max v w)} (Λ := Λ) B ⥤
          NovikovIsocrystal.{w, max u (max v w)} (Λ := Λ) C) ≅
      (baseChangeFunctor (g.comp f) :
        NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A ⥤
          NovikovIsocrystal.{w, max u (max v w)} (Λ := Λ) C) :=
  NovikovIsocrystal.baseChangeCompIso f g
noncomputable example {D : Type u} [CommRing D] (q : A →+* D) :
    (NovikovIsocrystal.vectToNovIsoc.{u, w} (Λ := Λ) (A := A) ⋙
      baseChangeFunctor q) ≅
      (FiniteProjectiveModule.baseChangeFunctor q ⋙
        NovikovIsocrystal.vectToNovIsoc.{u, max u w} (Λ := Λ) (A := D)) :=
  NovikovIsocrystal.constIsocrystalBaseChangeIso q
example {D : Type u} [CommRing D] (q : A →+* D)
    (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A)
    (hM₀ : M₀.IsConstant) :
    NovikovIsocrystal.IsConstant.{u, max u w} (baseChange q M₀) :=
  hM₀.baseChange q
example (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A)
    (r : RealNovikovSeries A) (m : M₀.M) : True := by
  have _ := NovikovIsocrystal.baseChangeIdLinearEquiv_tmul A M₀ r m
  have _ := NovikovIsocrystal.baseChangeIdLinearEquiv_symm_apply A M₀ m
  trivial
example {C : Type w} [CommRing C] (f : A →+* B) (g : B →+* C)
    (M₀ : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A)
    (c : RealNovikovSeries C) (b : RealNovikovSeries B) (m : M₀.M) : True := by
  have _ := NovikovIsocrystal.baseChangeCompLinearEquiv_tmul f g M₀ c b m
  have _ := NovikovIsocrystal.baseChangeCompLinearEquiv_symm_tmul f g M₀ c m
  trivial
example {D : Type u} [CommRing D] (q : A →+* D)
    (P₀ : FiniteProjectiveModule.{u, w} A) (s : RealNovikovSeries D)
    (r : RealNovikovSeries A) (p : P₀.M) : True := by
  have _ := NovikovIsocrystal.constIsocrystalBaseChangeIso_hom_tmul
    (Λ := Λ) q P₀ s r p
  have _ := NovikovIsocrystal.constIsocrystalBaseChangeTensor (Λ := Λ) q P₀ s p
  trivial
example (f : Module.Dual (RealNovikovSeries A) M.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from M.dual.frobeniusEquiv f) x =
      frobeniusRingHom (Λ := Λ) (f (M.frobeniusEquiv.symm x)) :=
  NovikovIsocrystal.dual_F_apply M f x
example (f : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N.M from (M.internalHom N).frobeniusEquiv f) x =
      N.frobeniusEquiv (f (M.frobeniusEquiv.symm x)) :=
  NovikovIsocrystal.internalHom_F_apply M N f x
noncomputable example (f : M ⟶ N) : N.dual ⟶ M.dual := f.dual
example (f : M ⟶ N) : (NovikovIsocrystal.Hom.dual f).toLinearMap = f.toLinearMap.dualMap := by
  simp
  rfl
noncomputable example (f : M ⟶ N) : True := by
  let _ := NovikovIsocrystal.Hom.internalHomPrecomp f N
  let _ := NovikovIsocrystal.Hom.internalHomPostcomp M f
  trivial
noncomputable example :
    (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ×
        NovikovIsocrystal.{u, v} (Λ := Λ) A ⥤
      NovikovIsocrystal.{u, v} (Λ := Λ) A :=
  NovikovIsocrystal.internalHomFunctor
noncomputable example :
    (NovikovIsocrystal.dualFunctor (Λ := Λ) (A := A) :
      (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ⥤
        NovikovIsocrystal.{u, max u v} (Λ := Λ) A).Additive :=
  inferInstance
noncomputable example (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A) :
    M₀ ≅ M₀.dual.dual :=
  NovikovIsocrystal.doubleDualIso M₀
noncomputable example (q : A →+* B)
    (M₀ N₀ : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A)
    (s t : RealNovikovSeries B)
    (f : M₀.M →ₗ[RealNovikovSeries A] N₀.M)
    (g : Module.Dual (RealNovikovSeries A) M₀.M) (m : M₀.M) : True := by
  let _ := NovikovIsocrystal.baseChangeInternalHomIso.{u, w, v} q M₀ N₀
  let _ := NovikovIsocrystal.baseChangeDualIso.{u, w, v} q M₀
  have _ := NovikovIsocrystal.baseChangeInternalHomLinearEquiv_tmul_apply.{u, w, v}
    q M₀ N₀ s t f m
  have _ := NovikovIsocrystal.baseChangeDualLinearEquiv_tmul_apply.{u, w, v}
    q M₀ s t g m
  have _ := NovikovIsocrystal.baseChangeInternalHomIso_naturality.{u, w, v}
    q (𝟙 M₀) (𝟙 N₀)
  have _ := NovikovIsocrystal.baseChangeDualIso_naturality.{u, w, v} q (𝟙 M₀)
  trivial

variable (P : FiniteProjectiveModule.{u, v} A)

example : NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P =
    constantSemilinearModuleOfAlgebra (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl P := rfl

example (Q : FiniteProjectiveModule.{u, w} A) :
    NovikovIsocrystal.ConstIsocrystalHomIso (Λ := Λ) P Q =
      constantSemilinearModuleInternalHomIsoOfAlgebra
        (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl P Q := rfl

noncomputable example (r : RealNovikovSeries A) (p : P.M) :
    (constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).M :=
  realNovikovConstantTensor P r p
example (r : RealNovikovSeries A) (p : P.M) :
    (constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).semilinearAut
        (realNovikovConstantTensor P r p) =
      realNovikovConstantTensor P
        (frobeniusRingHom (Λ := Λ) (A := A) r) p :=
  realNovikovConstantTensor_semilinearAut P r p
noncomputable example :
    (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P).toSemilinearModule ≅
      constantSemilinearModule
        (realNovikovExtendedRingWithAut (Λ := Λ) A) P :=
  NovikovIsocrystal.constIsocrystalToSemilinearModuleIso P
example (r : RealNovikovSeries A) (p : P.M) :
    (NovikovIsocrystal.constIsocrystalToSemilinearModuleIso
      (Λ := Λ) P).hom (r ⊗ₜ[A] p) =
        realNovikovConstantTensor P r p :=
  NovikovIsocrystal.constIsocrystalToSemilinearModuleIso_hom_tmul P r p
example (r : RealNovikovSeries A) (p : P.M) :
    (NovikovIsocrystal.constIsocrystalToSemilinearModuleIso
      (Λ := Λ) P).inv (realNovikovConstantTensor P r p) = r ⊗ₜ[A] p :=
  NovikovIsocrystal.constIsocrystalToSemilinearModuleIso_inv_tmul P r p
noncomputable example :
    NovikovIsocrystal.vectToNovIsoc.{u, v} (Λ := Λ) (A := A) ⋙
        NovikovIsocrystal.toSemilinearModuleFunctor (Λ := Λ) A ≅
      constantSemilinearModuleFunctor
        (realNovikovExtendedRingWithAut (Λ := Λ) A) :=
  NovikovIsocrystal.vectToNovIsocToSemilinearModuleIso A
noncomputable example :
    (constantSemilinearModuleFunctor
      (realNovikovExtendedRingWithAut (Λ := Λ) A) :
        FiniteProjectiveModule.{u, v} A ⥤
          SemilinearModule.{u, max u v}
            (realNovikovRingWithAut (Λ := Λ) A)).FullyFaithful :=
  realNovikovConstantSemilinearModuleFunctorFullyFaithful A
noncomputable example :
    (NovikovIsocrystal.vectToNovIsoc.{u, v}
      (Λ := Λ) (A := A)).FullyFaithful :=
  NovikovIsocrystal.vectToNovIsoc.fullyFaithfulViaSemilinear
example :
    NovikovIsocrystal.vectToNovIsoc.fullyFaithfulViaSemilinear.{u, v}
        (Λ := Λ) (A := A) = NovikovIsocrystal.vectToNovIsoc.fullyFaithful :=
  NovikovIsocrystal.vectToNovIsoc_fullyFaithfulViaSemilinear_eq

end RealNovikovSemilinearSpecialization

noncomputable section IsocrystalCore

open CategoryTheory

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type*} [CommRing A]
variable {M N P : NovikovIsocrystal (Λ := Λ) A}

example : M.toFiniteProjectiveModule.M = M.M := by
  simp
example : NovikovIsocrystal.mk (Λ := Λ) (A := A) (NovikovIsocrystal.M M) M.frobeniusEquiv =
    M := rfl
example (f : NovikovIsocrystal.Hom M N) :
    NovikovIsocrystal.Hom.mk f.toLinearMap f.commute_frobenius = f := rfl
example (f : NovikovIsocrystal.Hom M N) (x : M.M) :
    N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) := by
  simp
example (f : M ⟶ N) (x : M.M) : N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) := by
  simp
example (f g : M ⟶ N) (h : ∀ x, f x = g x) : f = g :=
  NovikovIsocrystal.Hom.ext h
example (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  simp
example (f g : M ⟶ N) :
    (0 : M ⟶ N).toLinearMap = 0 ∧
      (f + g).toLinearMap = f.toLinearMap + g.toLinearMap ∧
      (-f).toLinearMap = -f.toLinearMap ∧
      (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by
  simp
example (e : M ≅ N) (x : M.M) (y : N.M) :
    NovikovIsocrystal.isoToLinearEquiv e x = e.hom x ∧
      (NovikovIsocrystal.isoToLinearEquiv e).symm y = e.inv y := by
  simp
example (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.frobeniusEquiv (e x) = e (M.frobeniusEquiv x)) (x : M.M) :
    (NovikovIsocrystal.isoOfLinearEquiv e h).hom x = e x := by
  simp
example (e : M ≅ N) :
    NovikovIsocrystal.isoOfLinearEquiv
      (NovikovIsocrystal.isoToLinearEquiv e)
      (NovikovIsocrystal.isoToLinearEquiv_commute_frobenius e) = e := by
  simp

end IsocrystalCore

section IsocrystalConstantness

open CategoryTheory LinearAlgebra

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]

example (P : FiniteProjectiveModule.{u, v} A) :
    (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P).IsConstant :=
  NovikovIsocrystal.constIsocrystal_isConstant P
example {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : M.IsConstant) (e : M ≅ N) : N.IsConstant :=
  hM.of_iso e
example {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (e : M ≅ N) : M.IsConstant ↔ N.IsConstant :=
  NovikovIsocrystal.isConstant_iff_of_iso e

example (M : NovikovIsocrystal.{u, u} (Λ := Λ) A)
    (L : M.Lattice)
    (hF : ∀ m : L.carrier, ∃ ε : ℝ, 0 < ε ∧
      M.frobeniusEquiv (m : M.M) - (m : M.M) ∈ L.shift ε) :
    M.IsConstant :=
  lattice_isocrystal_isConstant M L hF

example (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    {N : Type v} [AddCommGroup N] [Module A N]
    (ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries N)
    (hψ : @Topology.IsClosedEmbedding M.M (RealNovikovSeries N)
      (Novikov.Topology.canonicalTopology (RealNovikovSeries A) M.M) inferInstance ψ)
    (hF : ∀ m, frobenius Λ (ψ m) = ψ (M.frobeniusEquiv m)) :
    NovikovIsocrystal.IsConstant.{u, v} M :=
  NovikovIsocrystal.isConstant_of_isClosedEmbedding ψ hψ hF

variable {B : Type u} [CommRing B]

example (f : A →+* B) (hf : Function.Injective f)
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    (hM : NovikovIsocrystal.IsConstant.{u, v} (baseChange f M)) :
    NovikovIsocrystal.IsConstant.{u, v} M :=
  hM.of_baseChange hf

end IsocrystalConstantness

section ConstantSeriesEquivalence

open LinearAlgebra TensorProduct

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]
variable (P : FiniteProjectiveModule.{u, v} A)

example :
    NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P =
      (letI : Module.FinitePresentation A P.M :=
        Module.finitePresentation_of_projective A P.M
       novikovModuleBaseChangeEquiv (A := A) (M := P.M) (ι := Unit)
        (⊤ : AddSubgroup ℝ)) :=
  NovikovIsocrystal.constIsocrystalToRealSeries_eq_novikovModuleBaseChangeEquiv P

example (r : RealNovikovSeries A) (p : P.M) :
    NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P (r ⊗ₜ[A] p) =
      r • (NovikovSeries.monomial p 0 : RealNovikovSeries P.M) := by
  simp

example (p : P.M) :
    (NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P).symm
        (NovikovSeries.monomial p 0 : RealNovikovSeries P.M) =
      (1 : RealNovikovSeries A) ⊗ₜ[A] p := by
  simp
  rfl

example (x : (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P).M) :
    NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P
        ((NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P).frobeniusEquiv x) =
      frobenius Λ
        (NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P x) :=
  NovikovIsocrystal.constIsocrystalToRealSeries_frobenius P x

example (x : RealNovikovSeries P.M) :
    (NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P).symm
        (frobenius Λ x) =
      (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P).frobeniusEquiv
        ((NovikovIsocrystal.constIsocrystalToRealSeries (Λ := Λ) P).symm x) :=
  NovikovIsocrystal.constIsocrystalToRealSeries_symm_frobenius P x

end ConstantSeriesEquivalence

section ConstantFunctorAPI

open CategoryTheory LinearAlgebra TensorProduct

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]
variable (P Q : FiniteProjectiveModule.{u, v} A)

-- No finiteness or projectivity is required of the tensor factor here.
example {M : Type v} [AddCommGroup M] [Module A M] [Module.Flat A M]
    (x : RealNovikovSeries A ⊗[A] M)
    (hx : TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x = x) :
    ∃ m : M, x = (1 : RealNovikovSeries A) ⊗ₜ[A] m :=
  NovikovIsocrystal.frobenius_fixed_points_tensor M x hx

example :
    (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).obj P =
      NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P :=
  NovikovIsocrystal.vectToNovIsoc_obj P

example (f : P ⟶ Q) :
    ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map f).toLinearMap =
      f.baseChange (RealNovikovSeries A) := by
  simp
  rfl

example (f : P ⟶ Q)
    (x : ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).obj P).M) :
    (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map f x =
      f.baseChange (RealNovikovSeries A) x := by
  simp
  rfl

example (f : P ⟶ Q) (r : RealNovikovSeries A) (p : P.M) :
    (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map f
        (r ⊗ₜ[A] p) =
      r ⊗ₜ[A] (show P.M →ₗ[A] Q.M from f) p :=
  (NovikovIsocrystal.vectToNovIsoc_map_apply (Λ := Λ) f (r ⊗ₜ[A] p)).trans
    (LinearMap.baseChange_tmul f r p)

example :
    (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).Additive :=
  inferInstance

example (f g : P ⟶ Q) :
    (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map (f + g) =
      (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map f +
        (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map g := by
  simp

example :
    (NovikovIsocrystal.ConstIsocrystalHomIso (Λ := Λ) P Q).hom.toLinearMap =
      (NovikovIsocrystal.ConstIsocrystalHomIsoModule
        (Λ := Λ) P Q).toLinearMap := by
  simp
  rfl

example :
    (NovikovIsocrystal.ConstIsocrystalHomIso (Λ := Λ) P Q).inv.toLinearMap =
      (NovikovIsocrystal.ConstIsocrystalHomIsoModule
        (Λ := Λ) P Q).symm.toLinearMap := by
  simp
  rfl

example (x : (NovikovIsocrystal.ConstIsocrystal
    (Λ := Λ) (P.homModule Q)).M) :
    (NovikovIsocrystal.ConstIsocrystalHomIso (Λ := Λ) P Q).hom x =
      NovikovIsocrystal.ConstIsocrystalHomIsoModule (Λ := Λ) P Q x := by
  simp
  rfl

example (f : (NovikovIsocrystal.internalHom
    (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) P)
    (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) Q)).M) :
    (NovikovIsocrystal.ConstIsocrystalHomIso (Λ := Λ) P Q).inv f =
      (NovikovIsocrystal.ConstIsocrystalHomIsoModule
        (Λ := Λ) P Q).symm f := by
  simp
  rfl

example (r : RealNovikovSeries A) (f : P.M →ₗ[A] Q.M) :
    (NovikovIsocrystal.ConstIsocrystalHomIso (Λ := Λ) P Q).hom
        (r ⊗ₜ[A] f) =
      r • f.baseChange (RealNovikovSeries A) :=
  NovikovIsocrystal.ConstIsocrystalHomIso_hom_tmul P Q r f

noncomputable example :
    (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).FullyFaithful :=
  NovikovIsocrystal.vectToNovIsoc.fullyFaithful

end ConstantFunctorAPI

section Multivariable
variable {S : Type*} [SetLike S ℝ] {Γ : S}
variable {ι : Type*} [Fintype ι]

section Zero

variable {M : Type*} [Zero M]

example (c : (ι → Γ) → M) (hc : IsNovikovSeries c) : NovikovSeries Γ ι M where
  coeff := c
  isNovikovFinite_support := hc

example : FunLike (NovikovSeries Γ ι M) (ι → Γ) M := inferInstance
example [Subsingleton M] : Subsingleton (NovikovSeries Γ ι M) := inferInstance
example [Finite Γ] [Finite M] : Finite (NovikovSeries Γ ι M) := inferInstance

example (f : NovikovSeries Γ ι M) (d : ι → Γ) : f.coeff d = f d := rfl

example (f : NovikovSeries Γ ι M) : f.support = Function.support f.coeff := rfl

example (f g : NovikovSeries Γ ι M) (h : ∀ d, f.coeff d = g.coeff d) : f = g := by
  ext d
  exact h d

example (f : OneVarNovikovSeries Γ M) (hf : f ≠ 0) : ∃ d, IsLeast f.support d :=
  f.exists_isLeast_support hf

example (f : NovikovSeries Γ ι M) (d : ι → Γ) :
    d ∈ f.support ↔ f d ≠ 0 := by
  simp
example (f : NovikovSeries Γ ι M) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (C : ℝ) :
    {d : f.support | ∑ i, w i * (d.val i : ℝ) ≤ C}.Finite := by
  exact (f.isNovikovFinite_support.northcott w hw).finite_le C

example (f : NovikovSeries Γ ι M) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hne : f.support.Nonempty) :
    ∃ d ∈ f.support, ∀ e ∈ f.support, ∑ i, w i * (d i : ℝ) ≤ ∑ i, w i * (e i : ℝ) := by
  have hf : IsNovikovFinite f.support := f.isNovikovSeries
  exact hf.exists_min_weight w hw hne

example {J : Type*} [Finite J] (x : J → NovikovSeries Γ Unit M)
    (hne : (⋃ j, (x j).support).Nonempty) :
    ∃ d ∈ ⋃ j, (x j).support, ∀ e ∈ ⋃ j, (x j).support, (d () : ℝ) ≤ (e () : ℝ) := by
  have hT : IsNovikovFinite (⋃ j, (x j).support) :=
    IsNovikovFinite.iUnion fun j => (x j).isNovikovSeries
  exact hT.exists_min_unit hne

example (a : M) (d : ι → Γ) :
    NovikovSeries.monomial a d d = a := by
  simp

example (d : ι → Γ) : NovikovSeries.monomial (0 : M) d = 0 := by simp

example {a : M} (ha : a ≠ 0) (d : ι → Γ) :
    (NovikovSeries.monomial a d).support = {d} := by simp [ha]

end Zero

open CategoryTheory in
example : (novikovSeriesFunctor Γ (Fin 2) :
    AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}).PreservesHomology := inferInstance

example {A B : Type*} [AddMonoid A] [AddMonoid B] (f : A →+ B) (s : NovikovSeries Γ ι B)
    (h : ∀ d, s d ∈ Set.range f) : ∃ t, map f t = s ∧ t.support ⊆ s.support :=
  exists_map_eq_and_support_subset f s h

example {A B : Type*} [AddMonoid A] [AddMonoid B] (g : A →+ B) (hg : Function.Injective g)
    (x : NovikovSeries Γ ι A) : (map g x).support = x.support := support_map_of_injective g hg x

example {M : Type*} [AddMonoid M] (f g : NovikovSeries Γ ι M) (d : ι → Γ) :
    (f + g).coeff d = f d + g d := by simp

example {M : Type*} [AddCommMonoid M] (f : ℕ → NovikovSeries Γ ι M) (d : ι → Γ) :
    (∑ i ∈ Finset.range 3, f i) d = ∑ i ∈ Finset.range 3, f i d := by simp

example {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : NovikovSeries Γ ι M) (d : ι → Γ) :
    NovikovSeries.coefficientLinearMap R d f = f d := by
  simp

example {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) :
    (map (Γ := Γ) (ι := ι) f).range = (map (Γ := Γ) (ι := ι) g).ker :=
  map_exact f g h

variable [AddSubmonoidClass S ℝ]

open scoped Pointwise in
example {A : Type*} [AddCommMonoid A] (f g : NovikovSeries Γ ι A) (α : A →+ A →+ A) :
    (f.convolution g α).support ⊆ f.support + g.support := f.support_convolution_subset g α

noncomputable example {A : Type*} [Semiring A] : Semiring (NovikovSeries Γ ι A) := inferInstance
noncomputable example : CommSemiring (NovikovSeries Γ ι ℕ) := inferInstance
noncomputable example {A : Type*} [Ring A] : Ring (NovikovSeries Γ ι A) := inferInstance

example (n : ℕ) : (n : NovikovSeries Γ ι ℕ) = algebraMap ℕ (NovikovSeries Γ ι ℕ) n := rfl
example (z : ℤ) : (z : NovikovSeries Γ ι ℤ) = algebraMap ℤ (NovikovSeries Γ ι ℤ) z := rfl

example {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    (x : NovikovSeries Γ ι A) (y : NovikovSeries Γ ι M) :
    x • y = x.convolution y (smulAddHom A M) := rfl

example {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    (a : A) (m : M) (d e : ι → Γ) :
    NovikovSeries.monomial a d • NovikovSeries.monomial m e =
      NovikovSeries.monomial (a • m) (d + e) := by simp

example {A : Type*} [NonUnitalNonAssocSemiring A] (a b : A) (d e : ι → Γ) :
    NovikovSeries.monomial a d * NovikovSeries.monomial b e =
      NovikovSeries.monomial (a * b) (d + e) := by simp

example {A : Type*} [CommSemiring A] :
    IsScalarTower A (NovikovSeries Γ ι A) (NovikovSeries Γ ι (NovikovSeries Γ ι A)) :=
  inferInstance

example {A : Type*} [CommSemiring A] :
    SMulCommClass A (NovikovSeries Γ ι A) (NovikovSeries Γ ι (NovikovSeries Γ ι A)) :=
  inferInstance

example (x : NovikovSeries Γ ι ℕ) (y : NovikovSeries Γ ι (NovikovSeries Γ ι ℕ)) (d : ι → Γ) :
    (x • y) d = x * y d := rfl

example (x : NovikovSeries Γ ι ℕ) (y : NovikovSeries Γ ι (NovikovSeries Γ ι ℕ)) :
    x • y = algebraMap _ _ x * y := Algebra.smul_def x y

section Rings
variable {A B : Type*} [CommRing A] [CommRing B]

example (a : A) (d : ι → Γ) :
    (algebraMapNovikov (Γ := Γ) (ι := ι) a : NovikovSeries Γ ι A) d =
      if d = 0 then a else 0 := by
  simp

example (a : A) (d : ι → Γ) :
    algebraMap A (NovikovSeries Γ ι A) a d = if d = 0 then a else 0 := by simp

example : Function.Injective
    (algebraMapNovikov (Γ := Γ) (ι := ι) (A := A)) :=
  algebraMapNovikov_injective

example (q : A →+* B) (hq : Function.Injective q) :
    Function.Injective (mapRingHom (Γ := Γ) (ι := ι) q) :=
  mapRingHom_injective q hq

end Rings

section ModuleProducts

variable {A : Type*} [CommRing A]
variable {N : Type*} [AddCommGroup N] [Module A N]
variable {κ : Type*} [Finite κ]

example (f : NovikovSeries Γ ι (κ → N)) (k : κ) (d : ι → Γ) :
    (novikovPiEquiv (A := A) Γ f k) d = f d k := by
  simp

example {P : κ → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module A (P i)]
    (f : ∀ i, NovikovSeries Γ ι (P i)) (k : κ) (d : ι → Γ) :
    (novikovPiEquiv (A := A) Γ).symm f d k = f k d := by simp

end ModuleProducts

section RingProducts

variable {I : Type*} (K : I → Type*) [∀ i, Semiring (K i)]

example (f : NovikovSeries Γ ι (∀ i, K i)) (i : I) (d : ι → Γ) :
    coeffwiseEvalRingHom K i f d = f d i := by
  simp

example (f : NovikovSeries Γ ι (∀ i, K i)) (i : I) (d : ι → Γ) :
    (coeffwisePiRingHom K f i) d = f d i := by
  simp

example (x : ∀ i, NovikovSeries Γ ι (K i)) :
    x ∈ (coeffwisePiRingHom K).rangeS ↔ IsNovikovFinite (⋃ i, (x i).support) :=
  mem_range_coeffwisePiRingHom_iff K x

example [Finite I] (x : ∀ i, NovikovSeries Γ ι (K i)) (d : ι → Γ) (i : I) :
    (coeffwisePiRingEquiv K).symm x d i = x i d := by simp

example [Finite I] (x : NovikovSeries Γ ι (∀ i, K i)) :
    (coeffwisePiRingEquiv K).symm (coeffwisePiRingEquiv K x) = x := by simp

end RingProducts

end Multivariable

example (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (hb : contractionOperator Λ K n a c b = b) :
    bSeq Λ K n a c b (n - 1) = b :=
  bSeq_last_eq_contractionOperator Λ K n hn a c b hb

end Novikov
