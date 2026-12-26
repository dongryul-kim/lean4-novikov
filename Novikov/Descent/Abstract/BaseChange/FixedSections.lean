module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face identities)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit of scalar extension)
import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (pullback comparison)
import Novikov.Descent.Abstract.Pullback -- shake: keep (first pullback)
import Novikov.LinearAlgebra.Projective.Coordinates

/-!
# Lifting fixed sections by a scalar transition equation

Choose a finite dual system on the source module. Fixed sections after base change satisfy
one matrix equation in these coordinates. Lifting scalar solutions is enough to lift the
sections, provided the ring maps in levels one and two are jointly injective. This works for
both a single map (exponent extension) and a family (coefficient projections).
-/

@[expose] public section

open Novikov.LinearAlgebra TensorProduct

namespace Novikov.Descent.Abstract.DescentDatum

section Coordinates

variable {C D : CosimplicialRing} (F : C.Hom D) (M : DescentDatum C)

private lemma baseChangeDual_pullback (l : Module.Dual C.R₁ M.M) (x : π₁s C M.M) :
    baseChangeDual D.π₁ (baseChangeDual F.f₁ l)
        ((F.pullbackBaseChangeπ₁ M.M).symm (baseChangeUnit F.f₂ x)) =
      F.f₂ (baseChangeDual C.π₁ l x) := by
  let := C.π₁.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | tmul s x =>
    rw [tmul_eq_smul_one_tmul]
    change baseChangeDual D.π₁ (baseChangeDual F.f₁ l) ((F.pullbackBaseChangeπ₁ M.M).symm
      (baseChangeUnit F.f₂ (s • baseChangeUnit C.π₁ x))) =
        F.f₂ (baseChangeDual C.π₁ l (s • baseChangeUnit C.π₁ x))
    have h : (F.pullbackBaseChangeπ₁ M.M).symm (baseChangeUnit F.f₂ (baseChangeUnit C.π₁ x)) =
        baseChangeUnit D.π₁ (baseChangeUnit F.f₁ x) := F.pullbackBaseChangeπ₁_symm_tmul M.M 1 x
    rw [map_smulₛₗ, map_smul, h, map_smul, map_smul, baseChangeDual_unit, baseChangeDual_unit,
      baseChangeDual_unit, smul_eq_mul, smul_eq_mul, map_mul, F.map_π₁_apply]

/-- Apply the inverse descent isomorphism to the second pullback of the section, then read
the first pullback in coordinates. The matrix on the right is defined over `C`. -/
private lemma fixedSections_transition {J : Type*} [Fintype J]
    (b : J → M.M) (l : J → Module.Dual C.R₁ M.M) (h : ∀ x, x = ∑ j, l j x • b j)
    (x : (M.baseChange F).fixedSections) (j : J) :
    D.π₁ (baseChangeDual F.f₁ (l j) x.val) = ∑ k,
      F.f₂ (baseChangeDual C.π₁ (l j) (M.φ.symm (baseChangeUnit C.π₂ (b k)))) *
        D.π₂ (baseChangeDual F.f₁ (l k) x.val) := by
  have e : baseChangeUnit D.π₁ (show baseChangeAlong F.f₁ M.M from x.val) =
      (F.baseChangeφ M).symm (baseChangeUnit D.π₂ x.val) :=
    (F.baseChangeφ M).eq_symm_apply.mpr x.property
  refine (baseChangeDual_unit D.π₁ (baseChangeDual F.f₁ (l j)) x.val).symm.trans ?_
  rw [e]
  conv_lhs => rw [eq_sum_baseChangeDual_smul F.f₁ b l h x.val]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ, map_smul, map_smul, smul_eq_mul, mul_comm]
  have hh : (F.baseChangeφ M).symm (baseChangeUnit D.π₂ (baseChangeUnit F.f₁ (b k))) =
      (F.pullbackBaseChangeπ₁ M.M).symm
        (baseChangeUnit F.f₂ (M.φ.symm (baseChangeUnit C.π₂ (b k)))) := by
    let := D.π₂.toAlgebra
    simpa only [one_smul, baseChangeUnit_apply] using F.baseChangeφ_symm_tmul M 1 1 (b k)
  rw [hh, baseChangeDual_pullback]

end Coordinates

variable {C : CosimplicialRing} {I : Type*} {D : I → CosimplicialRing}
  (F : ∀ i, C.Hom (D i)) (M : DescentDatum C)

/-- Joint injectivity in level two detects the fixed-section equation. -/
theorem mem_fixedSections_iff_forall_baseChange
    (h₂ : Function.Injective (RingHom.pi fun i => (F i).f₂)) (m : M.M) :
    m ∈ M.fixedSections ↔
      ∀ i, baseChangeUnit (F i).f₁ m ∈ (M.baseChange (F i)).fixedSections := by
  refine ⟨fun h i => M.delta_baseChange_unit _ h, fun h => ?_⟩
  let := C.π₂.toAlgebra
  change M.delta m = baseChangeUnit C.π₂ m
  apply eq_of_forall_baseChangeUnit_eq _ h₂
  intro i
  apply ((F i).pullbackBaseChangeπ₂ M.M).symm.injective
  rw [← (F i).baseChangeφ_unit]
  exact (h i : (F i).baseChangeφ M _ = _).trans
    ((F i).pullbackBaseChangeπ₂_symm_tmul M.M 1 m).symm

/-- If every solution of a finite scalar transition equation lifts coordinatewise, every
family of fixed sections lifts uniquely. -/
theorem bijective_pi_baseChangeFixedSections_of_transition
    (h₁ : Function.Injective (RingHom.pi fun i => (F i).f₁))
    (h₂ : Function.Injective (RingHom.pi fun i => (F i).f₂))
    (lift : ∀ {n : ℕ} (a : Fin n → Fin n → C.R₂) (g : ∀ i, Fin n → (D i).R₁),
      (∀ i j, (D i).π₁ (g i j) = ∑ k, (F i).f₂ (a j k) * (D i).π₂ (g i k)) →
      ∀ j, ∃ r, ∀ i, (F i).f₁ r = g i j) :
    Function.Bijective (fun x : M.fixedSections => fun i => M.baseChangeFixedSections (F i) x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact eq_of_forall_baseChangeUnit_eq _ h₁ fun i => congrArg Subtype.val (congrFun h i)
  intro x
  obtain ⟨n, b, l, hb⟩ := exists_sum_dual_smul C.R₁ M.M
  let g := fun i j => baseChangeDual (F i).f₁ (l j) (x i).val
  let a := fun j k => baseChangeDual C.π₁ (l j) (M.φ.symm (baseChangeUnit C.π₂ (b k)))
  choose r hr using lift a g (fun i => fixedSections_transition (F i) M b l hb (x i))
  let m := ∑ j, r j • b j
  have hm (i : I) : baseChangeUnit (F i).f₁ m = (x i).val := by
    refine Eq.trans ?_ (eq_sum_baseChangeDual_smul (F i).f₁ b l hb (x i).val).symm
    simp only [m, map_sum, map_smulₛₗ, hr, g]
  refine ⟨⟨m, (M.mem_fixedSections_iff_forall_baseChange F h₂ m).mpr ?_⟩, funext fun i =>
    Subtype.ext (hm i)⟩
  intro i
  exact (hm i).symm ▸ (x i).property

/-- Single-map form of the scalar lifting criterion for fixed sections. -/
theorem bijective_baseChangeFixedSections_of_transition {D : CosimplicialRing} (f : C.Hom D)
    (h₁ : Function.Injective f.f₁) (h₂ : Function.Injective f.f₂)
    (lift : ∀ {n : ℕ} (a : Fin n → Fin n → C.R₂) (g : Fin n → D.R₁),
      (∀ j, D.π₁ (g j) = ∑ k, f.f₂ (a j k) * D.π₂ (g k)) → ∀ j, g j ∈ Set.range f.f₁) :
    Function.Bijective (M.baseChangeFixedSections f) := by
  have h := M.bijective_pi_baseChangeFixedSections_of_transition (D := fun _ : Unit => D)
    (fun _ => f) (fun _ _ he => h₁ (congrFun he ())) (fun _ _ he => h₂ (congrFun he ()))
    (fun a g hg j => by
      obtain ⟨r, hr⟩ := lift a (g ()) (hg ()) j
      exact ⟨r, fun _ => hr⟩)
  exact (Equiv.funUnique Unit (M.baseChange f).fixedSections).bijective.comp h

end Novikov.Descent.Abstract.DescentDatum
