module

import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.BaseChange.AlongHom
import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
import Novikov.LinearAlgebra.BaseChange.Coherence
import Novikov.LinearAlgebra.BaseChange.Flat
import Novikov.LinearAlgebra.BaseChange.Hom
import Novikov.LinearAlgebra.LinearMap -- shake: keep (composition and naturality)
import Novikov.LinearAlgebra.Projective -- shake: keep (forgetful functor)
import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (base change functor)
import Novikov.LinearAlgebra.Projective.Hom
import Novikov.LinearAlgebra.Semilinear
import Novikov.LinearAlgebra.ProdModule.Tensor
import Novikov.RingTheory.ModuleLifting
import Novikov.Topology.ModuleTopology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Linear algebra API smoke tests

Test finite projective modules, scalar extension, reduction and module topology independently
of the series, descent and isocrystal APIs.
-/

namespace Novikov

section ModuleTopology

open Novikov.Topology TensorProduct

variable {R S M : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [Module.Projective R M]

example [TopologicalSpace M] [IsModuleTopology R M] [Module.Finite R M] :
    (Module.Dual.eval R M).IsWeak :=
  isWeak_of_finite_projective R M

example [T2Space R] : @T2Space M (moduleTopology R M) := by
  let := moduleTopology R M
  exact t2Space_of_projective R M

example [CommSemiring S] [TopologicalSpace S] [IsTopologicalSemiring S] [Algebra R S]
    [Module.Finite R M] (h : _root_.Topology.IsClosedEmbedding (algebraMap R S)) :
    @_root_.Topology.IsClosedEmbedding M (S ⊗[R] M) (moduleTopology R M)
      (moduleTopology S (S ⊗[R] M)) (TensorProduct.mk R S M 1) :=
  isClosedEmbedding_baseChange h M

end ModuleTopology

section Modules

open LinearAlgebra TensorProduct

variable {R S M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]

example [CommRing S] [Algebra R S] [Module.Projective R M] :
    Module.Projective S (S ⊗[R] M) :=
  inferInstance

example {B : Type*} [CommRing B] [AddCommGroup N] [Module R N] [Module.Projective R M]
    (q : R →+* B) (hq : Function.Surjective q) :
    Function.Surjective (LinearAlgebra.baseChangeMap q :
      (M →ₗ[R] N) → (baseChangeAlong q M →ₗ[B] baseChangeAlong q N)) :=
  RingTheory.baseChangeMap_surjective_of_projective q hq

-- Reflection only needs a projective target, and the ideal need not be square-zero.
example [CommRing S] [AddCommGroup N] [Module R N] [Module.Projective R N]
    (q : R →+* S) (hq : Function.Surjective q) (hK : IsNilpotent (RingHom.ker q))
    (f : M →ₗ[R] N) (hf : Function.Bijective (baseChangeMap q f)) : Function.Bijective f :=
  RingTheory.bijective_of_baseChangeMap_bijective q hq hK f hf

example [CommRing S] [AddCommGroup N] [Module R N] [Module.Projective R M]
    [Module.Projective R N] (q : R →+* S) (hq : Function.Surjective q)
    (hK : IsNilpotent (RingHom.ker q)) (e : baseChangeAlong q M ≃ₗ[S] baseChangeAlong q N) :
    ∃ f : M ≃ₗ[R] N, baseChangeLinearEquiv q f = e :=
  RingTheory.exists_linearEquiv_lift_of_isNilpotent_ker q hq hK e

example [Module.Finite R M] [Module.Projective R M] {I : Type*} (T : I → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)] (s : ∀ i, T i) (m : M) (i : I) :
    tensorProductPiLeftOfFiniteProjective (R := R) T M (s ⊗ₜ[R] m) i = s i ⊗ₜ[R] m := rfl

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

example (q : A →+* B) (hq : Function.Surjective q) (hK : IsNilpotent (RingHom.ker q))
    (T : FiniteProjectiveModule.{u, u} B) :
    ∃ U : FiniteProjectiveModule.{u, u} A, Nonempty (U.baseChange q ≅ T) :=
  FiniteProjectiveModule.exists_lift_of_isNilpotent_ker q hq hK T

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

example [Algebra A B] (f : A →+* B) (e : M ≃ₗ[A] N) (b : B) (m : M) :
    baseChangeLinearEquiv f e (b ⊗ₜ[A,f] m) = b ⊗ₜ[A,f] e m := by simp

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
    LinearMap.tensorProduct A S M N (s ⊗ₜ[A] φ) = s • LinearMap.baseChange S φ :=
  LinearMap.tensorProduct_tmul s φ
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

variable {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

-- Naturality and evaluation do not require finiteness or projectivity.
example (f : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    LinearMap.tensorProduct R S M P ((LinearMap.lcomp R P f).baseChange S x) =
      LinearMap.tensorProduct R S N P x ∘ₗ f.baseChange S :=
  LinearMap.tensorProduct_lcomp f x

example (g : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    LinearMap.tensorProduct R S M P ((LinearMap.llcomp R M N P g).baseChange S x) =
      g.baseChange S ∘ₗ LinearMap.tensorProduct R S M N x :=
  LinearMap.tensorProduct_llcomp g x

example (x : S ⊗[R] M) (y : S ⊗[R] Module.Dual R M) :
    LinearMap.tensorProduct R S (Module.Dual R M) R ((Module.Dual.eval R M).baseChange S x) y =
      LinearMap.tensorProduct R S M R y x :=
  LinearMap.congr_fun₂ (LinearMap.tensorProduct_baseChange_eval R S M) x y

variable [Module.Finite R M] [Module.Projective R M]

example [Module.Finite R N] : Module.Finite R (M →ₗ[R] N) := inferInstance
example [Module.Projective R N] : Module.Projective R (M →ₗ[R] N) := inferInstance

example : (homBaseChangeEquiv S).toLinearMap = LinearMap.tensorProduct R S M N :=
  homBaseChangeEquiv_toLinearMap S

example (s t : S) (f : M →ₗ[R] N) (m : M) :
    homBaseChangeEquiv S (s ⊗ₜ[R] f) (t ⊗ₜ[R] m) = s • (t ⊗ₜ[R] f m) :=
  homBaseChangeEquiv_apply_tmul s f t m

example (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M)).baseChange S x) =
      homBaseChangeEquiv S x := by simp

example (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.llcomp R M N N LinearMap.id).baseChange S x) =
      homBaseChangeEquiv S x := by simp

-- The intermediate module `N` and the target `P` are arbitrary.
example (f : M →ₗ[R] N) (g : N →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] P)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R P (g.comp f)).baseChange S x) =
      (homBaseChangeEquiv S x ∘ₗ g.baseChange S) ∘ₗ f.baseChange S := by
  rw [homBaseChangeEquiv_lcomp, LinearMap.baseChange_comp, LinearMap.comp_assoc]

example (f : M →ₗ[R] M) (g : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S
        (((LinearMap.llcomp R M N P g).comp (LinearMap.lcomp R N f)).baseChange S x) =
      (g.baseChange S).comp ((homBaseChangeEquiv S x).comp (f.baseChange S)) :=
  homBaseChangeEquiv_internalHomMap f g x

example : IsBaseChange S (Module.Dual.baseChange (R := R) (V := M) S) :=
  isBaseChange_dual_baseChange S

example (s : S) (f : Module.Dual R M) :
    dualBaseChangeEquiv S (s ⊗ₜ[R] f) = s • Module.Dual.baseChange S f := by
  simp

example [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N)
    (x : S ⊗[R] Module.Dual R N) :
    dualBaseChangeEquiv S (f.dualMap.baseChange S x) =
      (f.baseChange S).dualMap (dualBaseChangeEquiv S x) :=
  dualBaseChangeEquiv_dualMap S f x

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

end Novikov
