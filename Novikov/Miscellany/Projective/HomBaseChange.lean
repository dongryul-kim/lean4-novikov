module

public import Novikov.Miscellany.Projective.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite projectivity and scalar extension of Hom modules
-/

@[expose] public section

namespace Novikov.Miscellany

open CategoryTheory LinearMap TensorProduct

section

variable {R : Type*} [CommRing R]

/-- Simultaneous postcomposition and precomposition on linear maps. -/
private def homMap {M N F G : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (gN : N →ₗ[R] G) (fM : F →ₗ[R] M) : (M →ₗ[R] N) →ₗ[R] (F →ₗ[R] G) :=
  (LinearMap.compRight R gN).comp (LinearMap.lcomp R N fM)

private theorem homMap_comp_eq_id {M N F G : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    {gN : N →ₗ[R] G} {fM : F →ₗ[R] M} {fN : G →ₗ[R] N} {gM : M →ₗ[R] F}
    (hM : fM.comp gM = .id) (hN : fN.comp gN = .id) :
    (homMap fN gM).comp (homMap gN fM) = LinearMap.id := by
  ext f x
  change fN (gN (f (fM (gM x)))) = f x
  rw [← LinearMap.comp_apply fM gM, hM, LinearMap.id_apply]
  exact LinearMap.congr_fun hN (f x)

/-- If M and N are finite projective over R, then Hom(M, N) is finite over R. -/
instance linearMap_finite_projective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] : Module.Finite R (M →ₗ[R] N) := by
  obtain ⟨nM, fM, gM, _, _, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨nN, fN, gN, _, _, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  exact Module.Finite.of_surjective (homMap fN gM)
    (LinearMap.surjective_of_comp_eq_id _ _ (homMap_comp_eq_id hM hN))

/-- If M and N are finite projective over R, then Hom(M, N) is projective over R. -/
instance linearMap_projective_projective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] : Module.Projective R (M →ₗ[R] N) := by
  obtain ⟨nM, fM, gM, _, _, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨nN, fN, gN, _, _, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  exact Module.Projective.of_split (homMap gN fM) (homMap fN gM) (homMap_comp_eq_id hM hN)

/-- The Hom between two finite projective modules as a finite projective module. -/
noncomputable def FiniteProjectiveModule.homModule (M₀ N₀ : FiniteProjectiveModule R) :
    FiniteProjectiveModule R where
  M := M₀.M →ₗ[R] N₀.M
  instFinite := linearMap_finite_projective (M := M₀.M) (N := N₀.M)
  instProjective := linearMap_projective_projective (M := M₀.M) (N := N₀.M)

/-- The natural map S ⊗[R] (M →ₗ[R] N) →ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) -/
def homBaseChangeMap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] (M →ₗ[R] N) →ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearMap.tensorProduct R S M N

/-- `homBaseChangeMap` is Mathlib's standard tensor-product map from a base
change of linear Hom to linear Hom between base changes. -/
lemma homBaseChangeMap_eq_tensorProduct {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    homBaseChangeMap (R := R) (M := M) (N := N) S =
      LinearMap.tensorProduct R S M N :=
  rfl

private theorem homMap_comp_homBaseChangeMap {M N F G : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (gN : N →ₗ[R] G) (fM : F →ₗ[R] M) (S : Type*) [CommRing S] [Algebra R S] :
    homMap (gN.baseChange S) (fM.baseChange S) ∘ₗ homBaseChangeMap S =
      homBaseChangeMap S ∘ₗ (homMap gN fM).baseChange S := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s f
  apply TensorProduct.AlgebraTensorModule.ext
  intro t x
  simp [homMap, homBaseChangeMap, LinearMap.tensorProduct, baseChangeHom]

/-- Hom commutes with base change for finite projective modules. -/
theorem homBaseChange_bijective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    Function.Bijective (homBaseChangeMap (R := R) (M := M) (N := N) S) := by
  obtain ⟨nM, fM, gM, _, _, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨nN, fN, gN, _, _, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  let F := Fin nM → R
  let G := Fin nN → R
  let up := homMap gN fM
  let down := homMap fN gM
  let upS := LinearMap.baseChange S up
  let downS := LinearMap.baseChange S down
  let up_hom := homMap (gN.baseChange S) (fM.baseChange S)
  let down_hom := homMap (fN.baseChange S) (gM.baseChange S)
  have h_free : Function.Bijective (homBaseChangeMap (R := R) (M := F) (N := G) S) := by
    let jF : IsBaseChange S ((TensorProduct.mk R S F) 1) := TensorProduct.isBaseChange R F S
    let jG : IsBaseChange S ((TensorProduct.mk R S G) 1) := TensorProduct.isBaseChange R G S
    have h_ibc : IsBaseChange S (jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1)) :=
      jF.linearMapLeftRight jG
    have hbc_eq : ∀ f : F →ₗ[R] G, LinearMap.baseChange S f =
        jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1) f := by
      intro f
      apply jF.algHom_ext
      intro x
      rw [IsBaseChange.linearMapLeftRightHom_comp_apply]
      rfl
    have hmap : (homBaseChangeMap (R := R) (M := F) (N := G) S) = h_ibc.equiv.toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro s f
      change homBaseChangeMap S (s ⊗ₜ f) = h_ibc.equiv (s ⊗ₜ f)
      rw [h_ibc.equiv_tmul]
      change s • LinearMap.baseChange S f =
          s • jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1) f
      rw [hbc_eq]
    rw [hmap]
    exact h_ibc.equiv.bijective
  have h_comm : up_hom ∘ₗ (homBaseChangeMap (M := M) (N := N) S) =
      (homBaseChangeMap (M := F) (N := G) S) ∘ₗ upS :=
    homMap_comp_homBaseChangeMap gN fM S
  have h_comm_down : (homBaseChangeMap (M := M) (N := N) S) ∘ₗ downS =
      down_hom ∘ₗ (homBaseChangeMap (M := F) (N := G) S) :=
    (homMap_comp_homBaseChangeMap fN gM S).symm
  let k := LinearEquiv.ofBijective _ h_free
  let inv : (S ⊗[R] M →ₗ[S] S ⊗[R] N) →ₗ[S] S ⊗[R] (M →ₗ[R] N) :=
    downS ∘ₗ (k.symm.toLinearMap ∘ₗ up_hom)
  have h_dnS_upS : downS.comp upS = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, show down.comp up = .id from homMap_comp_eq_id hM hN,
      LinearMap.baseChange_id]
  have h_dn_up : down_hom.comp up_hom = LinearMap.id := by
    apply homMap_comp_eq_id
    · rw [← LinearMap.baseChange_comp, hM, LinearMap.baseChange_id]
    · rw [← LinearMap.baseChange_comp, hN, LinearMap.baseChange_id]
  have h_left : ∀ x, inv (homBaseChangeMap S x) = x := fun x => by
    change downS (k.symm (up_hom (homBaseChangeMap S x))) = x
    rw [← LinearMap.comp_apply up_hom (homBaseChangeMap S), h_comm, LinearMap.comp_apply]
    change downS (k.symm (k (upS x))) = x
    rw [k.symm_apply_apply]
    exact LinearMap.congr_fun h_dnS_upS x
  have h_right : ∀ x, homBaseChangeMap S (inv x) = x := fun x => by
    change homBaseChangeMap S (downS (k.symm (up_hom x))) = x
    rw [← LinearMap.comp_apply (homBaseChangeMap S) downS, h_comm_down, LinearMap.comp_apply]
    change down_hom (k (k.symm (up_hom x))) = x
    rw [k.apply_symm_apply]
    exact LinearMap.congr_fun h_dn_up x
  exact ⟨Function.LeftInverse.injective h_left, Function.RightInverse.surjective h_right⟩

/-- Formula for `homBaseChangeMap` on a pure tensor. -/
@[simp]
theorem homBaseChangeMap_tmul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (S : Type*) [CommRing S] [Algebra R S] (s : S) (f : M →ₗ[R] N) :
    homBaseChangeMap (R := R) (M := M) (N := N) S (s ⊗ₜ[R] f) =
      s • LinearMap.baseChange S f :=
  rfl

/-- Hom commutes with base change for finite projective modules. -/
noncomputable def homBaseChangeEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    (S ⊗[R] (M →ₗ[R] N)) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearEquiv.ofBijective (LinearMap.tensorProduct R S M N)
    (homBaseChange_bijective S)

/-- Formula for `homBaseChangeEquiv` on a pure tensor. -/
@[simp]
theorem homBaseChangeEquiv_tmul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] (s : S) (f : M →ₗ[R] N) :
    homBaseChangeEquiv (R := R) (M := M) (N := N) S (s ⊗ₜ[R] f) =
      s • LinearMap.baseChange S f :=
  homBaseChangeMap_tmul S s f

/-- Compatibility of `homBaseChangeEquiv` with precomposition. -/
lemma homBaseChangeEquiv_precomp {S M N P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : N →ₗ[R] P => g.comp f
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (N →ₗ[R] P) →ₗ[R] (M →ₗ[R] P))) x) =
    (homBaseChangeEquiv (R := R) (M := N) (N := P) S x) ∘ₗ
      LinearMap.baseChange S f := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.add_comp]
  | tmul s g =>
      apply LinearMap.ext
      intro y
      simp [LinearMap.baseChange_tmul, LinearMap.baseChange_comp,
        LinearMap.smul_apply]

/-- Compatibility of `homBaseChangeEquiv` with postcomposition. -/
lemma homBaseChangeEquiv_postcomp {S M N P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : M →ₗ[R] N => f.comp g
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] P))) x) =
    LinearMap.baseChange S f ∘ₗ
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.comp_add]
  | tmul s g =>
      apply LinearMap.ext
      intro y
      simp [LinearMap.baseChange_tmul, LinearMap.baseChange_comp,
        LinearMap.smul_apply]

/-- The Hom/base-change equivalence intertwines simultaneous precomposition
and postcomposition with the corresponding base-changed maps. -/
lemma homBaseChangeEquiv_internalHomMap
    {S M' M N N' : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M'] [Module R M'] [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup N'] [Module R N'] [Module.Finite R N'] [Module.Projective R N']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (x : TensorProduct R S (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M') (N := N') S)
        ((LinearMap.baseChange S
          ((LinearMap.llcomp R M' N N' g).comp
            (LinearMap.lcomp R N f))) x) =
      (LinearMap.baseChange S g).comp
        ((homBaseChangeEquiv (R := R) (M := M) (N := N) S x).comp
          (LinearMap.baseChange S f)) := by
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hpost :
      LinearMap.llcomp R M' N N' g =
        ({ toFun := fun h : M' →ₗ[R] N => g.comp h
           map_add' := by intro h k; ext m; simp
           map_smul' := by intro r h; ext m; simp } :
          (M' →ₗ[R] N) →ₗ[R] (M' →ₗ[R] N')) := by
    ext h m
    rfl
  rw [hpost, homBaseChangeEquiv_postcomp]
  have hpre :
      LinearMap.lcomp R N f =
        ({ toFun := fun h : M →ₗ[R] N => h.comp f
           map_add' := by intro h k; ext m; simp
           map_smul' := by intro r h; ext m; simp } :
          (M →ₗ[R] N) →ₗ[R] (M' →ₗ[R] N)) := by
    ext h m
    rfl
  rw [hpre, homBaseChangeEquiv_precomp]

/-- Precomposition with the identity is the identity on Hom spaces. -/
@[simp]
lemma lcomp_id (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext g x
  rfl

/-- Postcomposition with the identity is the identity on Hom spaces. -/
@[simp]
lemma llcomp_id (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N) =
      (LinearMap.id : (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N)) := by
  ext g x
  rfl

/-- Precomposition with a composite is the composite of the precompositions,
in reverse order (precomposition is contravariant). -/
lemma lcomp_comp {M M₂ M₃ N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) :
    LinearMap.lcomp R N (g.comp f) =
      (LinearMap.lcomp R N f).comp (LinearMap.lcomp R N g) := by
  ext h x
  rfl

/-- Postcomposition with a composite is the composite of the postcompositions.
-/
lemma llcomp_comp {M N P Q : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    (f : N →ₗ[R] P) (g : P →ₗ[R] Q) :
    LinearMap.llcomp R M N Q (g.comp f) =
      ((LinearMap.llcomp R M P Q g).comp (LinearMap.llcomp R M N P f) :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] Q)) := by
  ext h x
  rfl

/-- Precomposition and postcomposition on Hom spaces commute. -/
lemma llcomp_comp_lcomp_comm {M₂ M₃ N P : Type*} [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (g : M₃ →ₗ[R] M₂) :
    (LinearMap.llcomp R M₃ N P f).comp (LinearMap.lcomp R N g) =
      (LinearMap.lcomp R P g).comp (LinearMap.llcomp R M₂ N P f) := by
  ext h x
  rfl

/-- Precomposition with the identity is the identity on the Hom/base-change
equivalence. -/
lemma homBaseChangeEquiv_precomp_id
    {S : Type*} [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S)
      ((LinearMap.baseChange S (LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M))) x) =
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S) x := by
  rw [lcomp_id, LinearMap.baseChange_id]
  simp

/-- Postcomposition with the identity is the identity on the Hom/base-change
equivalence. -/
lemma homBaseChangeEquiv_postcomp_id
    {S : Type*} [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S)
      ((LinearMap.baseChange S (LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N))) x) =
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S) x := by
  rw [llcomp_id, LinearMap.baseChange_id]
  simp

/-- Precomposition by `f` at the level of `homBaseChangeEquiv`, in the
`LinearMap.lcomp` formulation. -/
lemma homBaseChangeEquiv_lcomp
    {S : Type*} [CommRing S] [Algebra R S]
    {M M' N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M' →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M') (N := N) S)
      ((LinearMap.baseChange S (LinearMap.lcomp R N f)) x) =
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) ∘ₗ
        LinearMap.baseChange S f := by
  change (homBaseChangeEquiv (R := R) (M := M') (N := N) S)
    ((LinearMap.baseChange S
      ({ toFun := fun g : M →ₗ[R] N => g.comp f
         map_add' := by intro g h; ext m; simp
         map_smul' := by intro r g; ext m; simp } :
        (M →ₗ[R] N) →ₗ[R] (M' →ₗ[R] N))) x) =
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) ∘ₗ
      LinearMap.baseChange S f
  exact homBaseChangeEquiv_precomp f x

/-- Postcomposition by `g` at the level of `homBaseChangeEquiv`, in the
`LinearMap.llcomp` formulation. -/
lemma homBaseChangeEquiv_llcomp
    {S : Type*} [CommRing S] [Algebra R S]
    {M N N' : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup N'] [Module R N'] [Module.Finite R N']
    [Module.Projective R N']
    (g : N →ₗ[R] N') (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N') S)
      ((LinearMap.baseChange S (LinearMap.llcomp R M N N' g)) x) =
      LinearMap.baseChange S g ∘ₗ
        (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) := by
  change (homBaseChangeEquiv (R := R) (M := M) (N := N') S)
    ((LinearMap.baseChange S
      ({ toFun := fun f : M →ₗ[R] N => g.comp f
         map_add' := by intro f h; ext m; simp
         map_smul' := by intro r f; ext m; simp } :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N'))) x) =
    LinearMap.baseChange S g ∘ₗ
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x)
  exact homBaseChangeEquiv_postcomp g x

/-- Precomposition with a composite corresponds to precomposition with the
factors, in the contravariant order. -/
lemma homBaseChangeEquiv_precomp_comp
    {S : Type*} [CommRing S] [Algebra R S]
    {M M' N P : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : M' →ₗ[R] M) (g : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    (homBaseChangeEquiv (R := R) (M := M') (N := P) S)
      ((LinearMap.baseChange S (LinearMap.lcomp R P (g.comp f))) x) =
      ((homBaseChangeEquiv (R := R) (M := N) (N := P) S x) ∘ₗ
          LinearMap.baseChange S g) ∘ₗ LinearMap.baseChange S f := by
  rw [lcomp_comp, LinearMap.baseChange_comp]
  rw [LinearMap.comp_apply]
  rw [homBaseChangeEquiv_lcomp (f := f)]
  rw [homBaseChangeEquiv_lcomp (f := g)]

/-- Postcomposition with a composite corresponds to postcomposition with the
factors, in the covariant order. -/
lemma homBaseChangeEquiv_postcomp_comp
    {S : Type*} [CommRing S] [Algebra R S]
    {M N P Q : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (f : N →ₗ[R] P) (g : P →ₗ[R] Q) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := Q) S)
      ((LinearMap.baseChange S (LinearMap.llcomp R M N Q (g.comp f))) x) =
      (LinearMap.baseChange S g) ∘ₗ (LinearMap.baseChange S f) ∘ₗ
        (homBaseChangeEquiv (R := R) (M := M) (N := N) S) x := by
  rw [llcomp_comp, LinearMap.baseChange_comp]
  rw [LinearMap.comp_apply]
  rw [homBaseChangeEquiv_llcomp (g := g)]
  rw [homBaseChangeEquiv_llcomp (g := f)]

/-- The Hom/base-change equivalence on a pure tensor, applied to a pure
tensor: evaluation after base change. -/
lemma homBaseChangeEquiv_apply_tmul
    {S : Type*} [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (s : S) (f : M →ₗ[R] N) (s' : S) (m : M) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S (s ⊗ₜ[R] f))
        (s' ⊗ₜ[R] m) = s • (s' ⊗ₜ[R] f m) := by
  rw [homBaseChangeEquiv_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul]
lemma homBaseChangeEquiv_baseChange_eval_apply {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] M) (y : S ⊗[R] Module.Dual R M) :
    (homBaseChangeEquiv (R := R) (M := Module.Dual R M) (N := R) S
      ((LinearMap.baseChange S (Module.Dual.eval R M)) x)) y =
    (homBaseChangeEquiv (R := R) (M := M) (N := R) S y) x := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
      simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul s m =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
      | tmul t f =>
          rw [LinearMap.baseChange_tmul]
          rw [homBaseChangeEquiv_tmul]
          rw [homBaseChangeEquiv_tmul]
          simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, Module.Dual.eval_apply]
          change (s * t) ⊗ₜ[R] f m = (t * s) ⊗ₜ[R] f m
          rw [mul_comm]

end

end Novikov.Miscellany
