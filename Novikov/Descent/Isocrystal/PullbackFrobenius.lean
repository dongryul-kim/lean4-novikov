import Novikov.Descent.Abstract.ExtendedRightAction
import Novikov.Descent.Isocrystal.FaceEqualizer
import Novikov.Descent.Isocrystal.FaceFrobenius

/-!
# Frobenius on pullbacks of real Novikov descent data

This file constructs Frobenius on the level-two and level-three pullbacks of a
real Novikov descent datum and proves compatibility with both level-three face
maps. The private pointwise bridges isolate kernel-sensitive specializations of
the abstract semilinear API.
-/

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract

namespace Novikov.Descent

/-- Compatibility bridge identifying the former ring-hom semilinear self-map
with the canonical bundled construction. Kept private for the legacy-shaped,
kernel-sensitive pointwise lemmas below. -/
private lemma baseChangeSemilinearSelf_eq_equiv
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : S ≃+* S)
    (hpair : RingHomInvPair σ.toRingHom σ.symm.toRingHom)
    (hpairSymm : RingHomInvPair σ.symm.toRingHom σ.toRingHom)
    (hσ : RingEquivFixes σ f) (hσinv : σ.symm.toRingHom.comp f = f)
    (M : Type*) [AddCommGroup M] [Module R M] :
    @baseChangeSemilinearSelf R S _ _ f σ.toRingHom σ.symm.toRingHom
        hpair hpairSymm hσ.comp_eq hσinv M _ _ =
      baseChangeSemilinearSelfEquiv f σ hσ M := by
  unfold baseChangeSemilinearSelf
  have he : RingHomInvPair.toRingEquiv σ.toRingHom σ.symm.toRingHom = σ := by
    apply RingEquiv.ext
    intro s
    rfl
  cases he
  rfl

/-- Pointwise form of `baseChangeSemilinearSelf_eq_equiv`, used to cross the
legacy compatibility boundary without unfolding either semilinear map. -/
private lemma baseChangeSemilinearSelf_apply_eq_equiv
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : S ≃+* S)
    (hpair : RingHomInvPair σ.toRingHom σ.symm.toRingHom)
    (hpairSymm : RingHomInvPair σ.symm.toRingHom σ.toRingHom)
    (hσ : RingEquivFixes σ f) (hσinv : σ.symm.toRingHom.comp f = f)
    (M : Type*) [AddCommGroup M] [Module R M] (x : baseChange_along f M) :
    @baseChangeSemilinearSelf R S _ _ f σ.toRingHom σ.symm.toRingHom
        hpair hpairSymm hσ.comp_eq hσinv M _ _ x =
      baseChangeSemilinearSelfEquiv f σ hσ M x :=
  congrArg (fun F => F x)
    (baseChangeSemilinearSelf_eq_equiv f σ hpair hpairSymm hσ hσinv M)

section FMDefinitions

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- Frobenius on `π₂^* M` (conjugate `id ⊗ F₂` on `π₁^* M` by the descent
cocycle). -/
noncomputable def FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    π₂s (realC A) M.M ≃ₛₗ[F2 (Λ := Λ) (A := A)] π₂s (realC A) M.M :=
  letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
  let F_sl := baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
    (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M
  ((LinearEquiv.symm M.φ).trans F_sl).trans M.φ

/-- Pointwise form of `FM2`, used to keep heavier face compatibility lemmas from
asking the kernel to unfold `FM2` while also checking a generic theorem
application. -/
lemma FM2_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    FM2 (Λ := Λ) A M x =
      (((M.φ.symm.trans
        (baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
          (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M)).trans M.φ) x) :=
  rfl

/-- Frobenius on `ρ₃^* M` constructed via `pullbackMap_13`. -/
noncomputable def FM3_13 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) (A := A)] ρ₃s (realC A) M.M :=
  ((LinearEquiv.symm (pullbackMap_13 (realC A) M.M M.φ)).trans
    (baseChangeSemilinearSelfEquiv (realC A).ρ₁ (F3Equiv (Λ := Λ) A)
      (F3Equiv_fixes_ρ₁ (Λ := Λ) A) M.M)).trans
    (pullbackMap_13 (realC A) M.M M.φ)

/-- Frobenius on `ρ₃^* M` constructed via `pullbackMap_23`. -/
noncomputable def FM3_23 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) (A := A)] ρ₃s (realC A) M.M :=
  ((LinearEquiv.symm (pullbackMap_23 (realC A) M.M M.φ)).trans
    (baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
      (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M.M)).trans
    (pullbackMap_23 (realC A) M.M M.φ)

-- Treat the heavy base-change constructions as opaque while unfolding the
-- conjugation: `whnf`/the kernel then only reduces the `LinearEquiv.trans`
-- coercion instead of chasing into the tensor/Frobenius bodies.
attribute [local irreducible] baseChangeSemilinearSelfEquiv pullbackMap_13 pullbackMap_23

/-- Pointwise form of `FM3_13`, isolating the (heavy) unfolding of the
conjugation into its own declaration. -/
lemma FM3_13_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (y : ρ₃s (realC A) M.M) :
    FM3_13 (Λ := Λ) A M y =
      pullbackMap_13 (realC A) M.M M.φ
        (baseChangeSemilinearSelfEquiv (realC A).ρ₁ (F3Equiv (Λ := Λ) A)
          (F3Equiv_fixes_ρ₁ (Λ := Λ) A) M.M
          ((pullbackMap_13 (realC A) M.M M.φ).symm y)) :=
  (LinearEquiv.trans_apply y).trans (congrArg _ (LinearEquiv.trans_apply y))

/-- Pointwise form of `FM3_23`. -/
lemma FM3_23_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (y : ρ₃s (realC A) M.M) :
    FM3_23 (Λ := Λ) A M y =
      pullbackMap_23 (realC A) M.M M.φ
        (baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
          (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M.M
          ((pullbackMap_23 (realC A) M.M M.φ).symm y)) :=
  (LinearEquiv.trans_apply y).trans (congrArg _ (LinearEquiv.trans_apply y))

/-- Legacy-shaped pointwise form of `FM2`, retained as an opaque bridge for the
kernel-sensitive face compatibility proofs. -/
private lemma FM2_apply_legacy (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    FM2 (Λ := Λ) A M x =
      (((M.φ.symm.trans
        (baseChangeSemilinearSelf (realC A).π₁ (F2 (Λ := Λ) A) (F2Inv (Λ := Λ) A)
          (F2_comp_π₁_eq (Λ := Λ) A) (F2Inv_comp_π₁_eq (Λ := Λ) A) M.M)).trans
        M.φ) x) := by
  rw [FM2_apply]
  rw [baseChangeSemilinearSelf_eq_equiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
    (F2_invPair (Λ := Λ) A) (F2_invPair_symm (Λ := Λ) A)
    (F2Equiv_fixes_π₁ (Λ := Λ) A) (F2Inv_comp_π₁_eq (Λ := Λ) A)]

-- Restore reducibility: the equalizer assembly below relies on `pullbackMap_12`
-- unfolding (in `hnat`) and produces a leaner term without the opaque marking.
attribute [local semireducible] baseChangeSemilinearSelfEquiv pullbackMap_13 pullbackMap_23

-- Apply the bundled generic chain at `realC A` with the heavy bodies opaque, so
-- the `exact` matches its conclusion syntactically.
attribute [local irreducible] baseChangeSemilinearSelfEquiv pullbackMap_13 pullbackMap_23

lemma FM3_13_eq_FM3_23 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    FM3_13 (Λ := Λ) A M = FM3_23 (Λ := Λ) A M := by
  ext y
  rw [FM3_13_apply, FM3_23_apply]
  exact Novikov.Descent.Abstract.FM3_13_eq_FM3_23_genericEquiv
    (F3Equiv (Λ := Λ) A) (F3Equiv_fixes_π₁₂ (Λ := Λ) A)
    (F3Equiv_fixes_ρ₁ (Λ := Λ) A) (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M y

attribute [local semireducible] baseChangeSemilinearSelfEquiv pullbackMap_13 pullbackMap_23


/-- The Frobenius on `ρ₃^* M`; uses the `_13` construction. -/
noncomputable def FM3 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) (A := A)] ρ₃s (realC A) M.M :=
  FM3_13 (Λ := Λ) A M

end FMDefinitions

section FrobeniusRightAction

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- The coordinate Frobenius automorphisms form one right action on `realC A`:
`σ₁` is the one-variable Frobenius, `σ₂ := F2Equiv`, and `σ₃ := F3Equiv`, with
the five last-vertex face laws supplied by the `F2Equiv`/`F3Equiv` face
compatibility lemmas. -/
noncomputable def realFrobeniusRightAction :
    Novikov.Descent.Abstract.CosimplicialRing.RightAction (realC A) where
  σ₁ := frobeniusRingEquiv (Λ := Λ) (A := A)
  σ₂ := F2Equiv (Λ := Λ) A
  σ₃ := F3Equiv (Λ := Λ) A
  σ₂_fixes_π₁ := F2Equiv_fixes_π₁ (Λ := Λ) A
  σ₂_intertwines_π₂ := F2Equiv_intertwines_π₂ (Λ := Λ) A
  σ₃_fixes_π₁₂ := F3Equiv_fixes_π₁₂ (Λ := Λ) A
  σ₃_intertwines_π₁₃ := F3Equiv_intertwines_π₁₃ (Λ := Λ) A
  σ₃_intertwines_π₂₃ := F3Equiv_intertwines_π₂₃ (Λ := Λ) A

/-- The level-one Frobenius in `realFrobeniusRightAction` fixes the
augmentation from the coefficient ring. -/
theorem realFrobeniusRightAction_σ₁_fixes_π₀ :
    RingEquivFixes
      (realFrobeniusRightAction (Λ := Λ) A).σ₁
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀ := by
  change RingEquivFixes (frobeniusRingEquiv (Λ := Λ) (A := A))
    (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀
  constructor
  apply RingHom.ext
  intro r
  change frobeniusRingEquiv (Λ := Λ) (A := A)
      (algebraMapNovikov (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) r) =
    algebraMapNovikov (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) r
  exact frobenius_algebraMap (Λ := Λ) r

/-- The coordinate Frobenius automorphisms form an extended right action on
`novikovExtendedCosimplicialRing`, with `σ₁` fixing its coefficient embedding. -/
noncomputable def realFrobeniusExtendedRightAction :
    ExtendedCosimplicialRing.RightAction
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A) :=
  { toRightAction := realFrobeniusRightAction (Λ := Λ) A
    σ₁_fixes_π₀ := realFrobeniusRightAction_σ₁_fixes_π₀ (Λ := Λ) A }

/-- The generic level-two action at `realFrobeniusRightAction` is exactly
`FM2`, definitionally. -/
lemma action₂_eq_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₂ M = FM2 (Λ := Λ) A M :=
  rfl

/-- The generic `13` level-three action at `realFrobeniusRightAction` is
exactly `FM3_13`, definitionally. -/
lemma action₃₁₃_eq_FM3_13 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₃₁₃ M = FM3_13 (Λ := Λ) A M :=
  rfl

/-- The generic `23` level-three action at `realFrobeniusRightAction` is
exactly `FM3_23`, definitionally. -/
lemma action₃₂₃_eq_FM3_23 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₃₂₃ M = FM3_23 (Λ := Λ) A M :=
  rfl

/-- The common level-three action is exactly `FM3`, definitionally. -/
lemma action₃_eq_FM3 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₃ M = FM3 (Λ := Λ) A M :=
  rfl

end FrobeniusRightAction

section DescentFrobenius

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

noncomputable local instance : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
noncomputable local instance : Algebra (realC A).R₁ (realC A).R₃ := (realC A).ρ₃.toAlgebra

/-- `π₁₃^*` as a linear map `π₂s M → ρ₃s M`, using the algebra structures
from `π₂` and `ρ₃`. -/
noncomputable def π₁₃star (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₂s (realC A) M →ₗ[(realC A).R₁] ρ₃s (realC A) M :=
  (π₁₃Linear (A := A)).rTensor M

/-- `π₂₃^*` as a linear map `π₂s M → ρ₃s M`. -/
noncomputable def π₂₃star (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₂s (realC A) M →ₗ[(realC A).R₁] ρ₃s (realC A) M :=
  (π₂₃Linear (A := A)).rTensor M

/-- `π₁₃^*` is the scalar extension `natExt` along `π₁₃`. -/
lemma π₁₃star_eq_natExt (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₁₃star A M = natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M := by
  apply LinearMap.ext
  intro w
  exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₁₃
    (realC A).ρ₃_eq_π₁₃_π₂.symm M (π₁₃Linear (A := A)) (fun _ => rfl) w).symm

/-- `π₂₃^*` is the scalar extension `natExt` along `π₂₃`. -/
lemma π₂₃star_eq_natExt (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₂₃star A M = natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M := by
  apply LinearMap.ext
  intro w
  exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₂₃
    (realC A).ρ₃_eq_π₂₃_π₂.symm M (π₂₃Linear (A := A)) (fun _ => rfl) w).symm

/-- The element `1 ⊗ m` in `π₂^* M` has equal `π₁₃`- and `π₂₃`-pullbacks. -/
lemma oneTmulπ₂_faces (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    (π₁₃star A M) (oneTmulπ₂ (A := A) M m) =
      (π₂₃star A M) (oneTmulπ₂ (A := A) M m) := by
  rw [π₁₃star_eq_natExt, π₂₃star_eq_natExt, oneTmulπ₂_apply]
  simp only [natExt_tmul, map_one]

/-- The unit map lands in the `13`/`23` equalizer, in natural-extension form,
matching the generic `EffectiveSecondFace` interface. -/
lemma oneTmulπ₂_eq_faces_natExt (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    (m : M) :
    natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M
        (oneTmulπ₂ (A := A) M m) =
      natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M
        (oneTmulπ₂ (A := A) M m) := by
  rw [← π₁₃star_eq_natExt, ← π₂₃star_eq_natExt]
  exact oneTmulπ₂_faces (A := A) M m

-- Treat both sides of the compatibility boundary, together with the pullback
-- constructions, as opaque while specialising `natExt_FM13`/`natExt_FM23` to
-- `realC A`. The generic conclusions then match syntactically, so the unifier
-- never unfolds the tensor/Frobenius bodies.
attribute [local irreducible] baseChangeSemilinearSelf baseChangeSemilinearSelfEquiv
  pullbackMap_13 pullbackMap_23 natExt

/-- Application of the legacy-shaped generic `natExt_FM13` at `realC A`.
Isolating this theorem keeps the kernel-sensitive specialization separate from
the canonical `FM2`/`FM3_13` wrapper rewrites. The public theorem below crosses
that compatibility boundary only through opaque pointwise bridge lemmas. -/
private lemma face13_FM2_app (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    (natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M.M)
        ((((M.φ.symm.trans
          (baseChangeSemilinearSelf (realC A).π₁ (F2 (Λ := Λ) A) (F2Inv (Λ := Λ) A)
            (F2_comp_π₁_eq (Λ := Λ) A) (F2Inv_comp_π₁_eq (Λ := Λ) A) M.M)).trans
          M.φ) x)) =
      pullbackMap_13 (realC A) M.M M.φ
        ((baseChangeSemilinearSelf (realC A).ρ₁ (F3 (Λ := Λ) A) (F3Inv (Λ := Λ) A)
            (F3_comp_ρ₁_eq (Λ := Λ) A) (F3Inv_comp_ρ₁_eq (Λ := Λ) A) M.M)
          ((pullbackMap_13 (realC A) M.M M.φ).symm
            ((natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M.M) x))) :=
  natExt_FM13 M (F2 (Λ := Λ) A) (F2Inv (Λ := Λ) A) (F3 (Λ := Λ) A)
    (F3Inv (Λ := Λ) A) (F2_comp_π₁_eq (Λ := Λ) A) (F2Inv_comp_π₁_eq (Λ := Λ) A)
    (F3_comp_ρ₁_eq (Λ := Λ) A) (F3Inv_comp_ρ₁_eq (Λ := Λ) A)
    (F3_comp_π₁₃_eq (Λ := Λ) A) x

/-- Compatibility: `π₁₃^* ∘ FM2 = FM3 ∘ π₁₃^*`.

Proof sketch:
1. Both sides are `F3`-semilinear maps `π₂s M → ρ₃s M`.
2. Unfold `FM2 = M.φ ∘ T₂_pi ∘ M.φ.symm` where `T₂_pi = baseChangeSemilinearSelf π₁ F2 ...`.
3. Unfold `FM3_13 = φ13 ∘ T₁_rho ∘ φ13.symm` where `φ13 = pullbackMap_13 M.φ`.
4. The key commutativity is packaged generically in `natExt_FM13` and specialised
   to `realC A` in `face13_FM2_app`; here we do only the light wrapper rewrites
   and cross to the canonical bundled map with an opaque pointwise bridge. This
   keeps the heavy application separate from the rewrite stack that previously
   triggered the deterministic timeout. -/
lemma face13_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    (π₁₃star A M.M) (FM2 (Λ := Λ) A M x) =
    FM3 (Λ := Λ) A M ((π₁₃star A M.M) x) := by
  rw [π₁₃star_eq_natExt]
  simp only [FM3]
  rw [FM3_13_apply]
  rw [FM2_apply_legacy]
  refine (face13_FM2_app A M x).trans ?_
  exact congrArg (pullbackMap_13 (realC A) M.M M.φ)
    (baseChangeSemilinearSelf_apply_eq_equiv (realC A).ρ₁ (F3Equiv (Λ := Λ) A)
      (F3_invPair (Λ := Λ) A) (F3_invPair_symm (Λ := Λ) A)
      (F3Equiv_fixes_ρ₁ (Λ := Λ) A) (F3Inv_comp_ρ₁_eq (Λ := Λ) A) M.M
      ((pullbackMap_13 (realC A) M.M M.φ).symm
        ((natExt (realC A).π₂ (realC A).π₁₃
          (realC A).ρ₃_eq_π₁₃_π₂.symm M.M) x)))

/-- Application of the generic `natExt_FM23` at the concrete `realC A`, with the
`FM2` unfolding kept out of the theorem application as in `face13_FM2_app`. -/
private lemma face23_FM2_app (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    (natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M.M)
        ((((M.φ.symm.trans
          (baseChangeSemilinearSelf (realC A).π₁ (F2 (Λ := Λ) A) (F2Inv (Λ := Λ) A)
            (F2_comp_π₁_eq (Λ := Λ) A) (F2Inv_comp_π₁_eq (Λ := Λ) A) M.M)).trans
          M.φ) x)) =
      pullbackMap_23 (realC A) M.M M.φ
        ((baseChangeSemilinearSelf (realC A).ρ₂ (F3 (Λ := Λ) A) (F3Inv (Λ := Λ) A)
            (F3_comp_ρ₂_eq (Λ := Λ) A) (F3Inv_comp_ρ₂_eq (Λ := Λ) A) M.M)
          ((pullbackMap_23 (realC A) M.M M.φ).symm
            ((natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M.M) x))) :=
  natExt_FM23 M (F2 (Λ := Λ) A) (F2Inv (Λ := Λ) A) (F3 (Λ := Λ) A)
    (F3Inv (Λ := Λ) A) (F2_comp_π₁_eq (Λ := Λ) A) (F2Inv_comp_π₁_eq (Λ := Λ) A)
    (F3_comp_ρ₂_eq (Λ := Λ) A) (F3Inv_comp_ρ₂_eq (Λ := Λ) A)
    (F3_comp_π₂₃_eq (Λ := Λ) A) x

/-- Compatibility: `π₂₃^* ∘ FM2 = FM3 ∘ π₂₃^*`.

Proof sketch: analogous to `face13_FM2`, using `FM3_13_eq_FM3_23` to replace
`FM3` with `FM3_23` which is defined via `pullbackMap_23`. -/
lemma face23_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    (π₂₃star A M.M) (FM2 (Λ := Λ) A M x) =
    FM3 (Λ := Λ) A M ((π₂₃star A M.M) x) := by
  rw [π₂₃star_eq_natExt]
  simp only [FM3]
  rw [FM3_13_eq_FM3_23]
  rw [FM3_23_apply]
  rw [FM2_apply_legacy]
  refine (face23_FM2_app A M x).trans ?_
  exact congrArg (pullbackMap_23 (realC A) M.M M.φ)
    (baseChangeSemilinearSelf_apply_eq_equiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
      (F3_invPair (Λ := Λ) A) (F3_invPair_symm (Λ := Λ) A)
      (F3Equiv_fixes_ρ₂ (Λ := Λ) A) (F3Inv_comp_ρ₂_eq (Λ := Λ) A) M.M
      ((pullbackMap_23 (realC A) M.M M.φ).symm
        ((natExt (realC A).π₂ (realC A).π₂₃
          (realC A).ρ₃_eq_π₂₃_π₂.symm M.M) x)))

attribute [local semireducible] baseChangeSemilinearSelf baseChangeSemilinearSelfEquiv
  pullbackMap_13 pullbackMap_23 natExt

lemma FM2_oneTmulπ₂_mem_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    (π₁₃star A M.M) (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m)) =
      (π₂₃star A M.M) (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m)) := by
  rw [face13_FM2, face23_FM2, oneTmulπ₂_faces]

lemma FM2_symm_oneTmulπ₂_mem_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    (π₁₃star A M.M) ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m)) =
      (π₂₃star A M.M) ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m)) := by
  apply (FM3 (Λ := Λ) A M).injective
  rw [← face13_FM2, ← face23_FM2]
  simp only [LinearEquiv.apply_symm_apply]
  exact oneTmulπ₂_faces A M.M m

end DescentFrobenius

end Novikov.Descent
