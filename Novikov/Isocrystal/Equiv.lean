import Novikov.Isocrystal.Basic

/-!
# Isomorphism conversions for Novikov isocrystals

This file converts between categorical isomorphisms of Novikov isocrystals and
Frobenius-compatible linear equivalences of their underlying modules.

## Main definitions

* `NovikovIsocrystal.isoToLinearEquiv`: the carrier linear equivalence of an
  isocrystal isomorphism.
* `NovikovIsocrystal.isoOfLinearEquiv`: the isocrystal isomorphism induced by a
  carrier linear equivalence and one forward Frobenius-compatibility equation.
-/

open CategoryTheory

namespace Novikov

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable {A : Type*} [CommRing A]

namespace NovikovIsocrystal

/-- Recover the underlying linear equivalence from an isomorphism of Novikov
isocrystals. -/
noncomputable def isoToLinearEquiv
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) :
    M.M ≃ₗ[RealNovikovSeries A] N.M :=
  LinearEquiv.ofLinear e.hom.toLinearMap e.inv.toLinearMap
    (congrArg Hom.toLinearMap e.inv_hom_id)
    (congrArg Hom.toLinearMap e.hom_inv_id)

@[simp]
lemma isoToLinearEquiv_toLinearMap
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) :
    (isoToLinearEquiv e).toLinearMap = e.hom.toLinearMap :=
  rfl

@[simp]
lemma isoToLinearEquiv_symm_toLinearMap
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) :
    (isoToLinearEquiv e).symm.toLinearMap = e.inv.toLinearMap :=
  rfl

@[simp]
lemma isoToLinearEquiv_apply
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) (x : M.M) :
    isoToLinearEquiv e x = e.hom x :=
  rfl

@[simp]
lemma isoToLinearEquiv_symm_apply
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) (x : N.M) :
    (isoToLinearEquiv e).symm x = e.inv x :=
  rfl

/-- The linear equivalence underlying an isocrystal isomorphism intertwines
Frobenius. -/
lemma isoToLinearEquiv_commute_frobenius
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) (x : M.M) :
    N.F_M (isoToLinearEquiv e x) = isoToLinearEquiv e (M.F_M x) :=
  e.hom.commute_frobenius x

/-- Bundle a Frobenius-compatible linear equivalence as an isomorphism of
Novikov isocrystals. Inverse compatibility follows from the forward equation. -/
noncomputable def isoOfLinearEquiv
    {M N : NovikovIsocrystal (Λ := Λ) A}
    (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.F_M (e x) = e (M.F_M x)) : M ≅ N where
  hom :=
    { toLinearMap := e.toLinearMap
      commute_frobenius := h }
  inv :=
    { toLinearMap := e.symm.toLinearMap
      commute_frobenius := by
        intro y
        apply e.injective
        calc
          e (M.F_M (e.symm y)) = N.F_M (e (e.symm y)) :=
            (h (e.symm y)).symm
          _ = N.F_M y := congrArg N.F_M (e.apply_symm_apply y)
          _ = e (e.symm (N.F_M y)) := (e.apply_symm_apply _).symm }
  hom_inv_id := by
    apply Hom.ext
    exact e.symm_apply_apply
  inv_hom_id := by
    apply Hom.ext
    exact e.apply_symm_apply

@[simp]
lemma isoOfLinearEquiv_hom_toLinearMap
    {M N : NovikovIsocrystal (Λ := Λ) A}
    (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.F_M (e x) = e (M.F_M x)) :
    (isoOfLinearEquiv e h).hom.toLinearMap = e.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquiv_inv_toLinearMap
    {M N : NovikovIsocrystal (Λ := Λ) A}
    (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.F_M (e x) = e (M.F_M x)) :
    (isoOfLinearEquiv e h).inv.toLinearMap = e.symm.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquiv_hom_apply
    {M N : NovikovIsocrystal (Λ := Λ) A}
    (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.F_M (e x) = e (M.F_M x)) (x : M.M) :
    (isoOfLinearEquiv e h).hom x = e x :=
  rfl

@[simp]
lemma isoOfLinearEquiv_inv_apply
    {M N : NovikovIsocrystal (Λ := Λ) A}
    (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.F_M (e x) = e (M.F_M x)) (x : N.M) :
    (isoOfLinearEquiv e h).inv x = e.symm x :=
  rfl

@[simp]
lemma isoToLinearEquiv_isoOfLinearEquiv
    {M N : NovikovIsocrystal (Λ := Λ) A}
    (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.F_M (e x) = e (M.F_M x)) :
    isoToLinearEquiv (isoOfLinearEquiv e h) = e := by
  ext x
  rfl

@[simp]
lemma isoOfLinearEquiv_isoToLinearEquiv
    {M N : NovikovIsocrystal (Λ := Λ) A} (e : M ≅ N) :
    isoOfLinearEquiv (isoToLinearEquiv e)
      (isoToLinearEquiv_commute_frobenius e) = e := by
  apply CategoryTheory.Iso.ext
  apply Hom.ext
  intro x
  rfl

end NovikovIsocrystal

end Novikov
