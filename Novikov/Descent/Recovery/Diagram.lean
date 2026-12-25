module

public import Novikov.Descent.Recovery.ModuleEqualizer
public import Novikov.Descent.Abstract.Descent.Basic -- shake: keep (generator map)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (direct API dependency)

/-!
# The recovery diagram and the equalizer lemma
-/

@[expose] public section

open TensorProduct
open Novikov.Miscellany Novikov.Descent.Abstract

namespace Novikov.Descent

section AbstractMaps

variable (C : CosimplicialRing)

/-- Generic bottom-row inclusion `π₂^* M → ρ₃^* M`, namely
`π₂₃^* φ ∘ π₁₂^*`.  Keeping this generic avoids unfolding the concrete
Novikov face maps when the real-exponent specialization is checked. -/
noncomputable def recoverBottomMapGeneric (M : DescentDatum C)
    (x : π₂s C M.M) : ρ₃s C M.M :=
  pullbackMap₂₃ C M.M M.φ
    (natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M x)

/-- Generic universal-property core for the bottom row: if `e.symm y` is in the
image of the natural extension along `π₁₂`, and that natural extension is
injective, then `y` has a unique preimage under `recoverBottomMapGeneric`. -/
lemma recoverBottomMapGeneric_equalizer_of_natExt (M : DescentDatum C) (y : ρ₃s C M.M)
    (hexists : ∃ x : π₂s C M.M,
      (pullbackMap₂₃ C M.M M.φ).symm y =
        natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M x)
    (hinj : Function.Injective (natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M)) :
    ∃! x : π₂s C M.M, recoverBottomMapGeneric C M x = y := by
  let e := pullbackMap₂₃ C M.M M.φ
  have hi : Function.Injective (recoverBottomMapGeneric C M) := e.injective.comp hinj
  obtain ⟨x, hx⟩ := hexists
  exact hi.existsUnique_iff_exists.mpr ⟨x, (e.symm_apply_eq.mp hx).symm⟩

/-- Generic left-square commutativity core for the recovery diagram.  The only
input beyond the cocycle is that the chosen element of `π₁^* M` has the same
extension to `ρ₁^* M` through `π₁₂` and `π₁₃`. -/
lemma recoverLeftSquareGeneric (M : DescentDatum C) (p : π₁s C M.M)
    (hp : natExt C.π₁ C.π₁₃ C.ρ₁_eq_π₁₃_π₁.symm M.M p =
      natExt C.π₁ C.π₁₂ C.ρ₁_eq_π₁₂_π₁.symm M.M p) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M (M.φ p) =
      recoverBottomMapGeneric C M (M.φ p) := by
  calc
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M (M.φ p)
        = pullbackMap₁₃ C M.M M.φ
            (natExt C.π₁ C.π₁₃ C.ρ₁_eq_π₁₃_π₁.symm M.M p) := by
            exact (pullbackMap_natExt C.π₁ C.π₂ C.π₁₃
              C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm M.M M.φ p).symm
    _ = pullbackMap₁₃ C M.M M.φ
            (natExt C.π₁ C.π₁₂ C.ρ₁_eq_π₁₂_π₁.symm M.M p) := by
            rw [hp]
    _ = pullbackMap₂₃ C M.M M.φ
          (pullbackMap₁₂ C M.M M.φ
            (natExt C.π₁ C.π₁₂ C.ρ₁_eq_π₁₂_π₁.symm M.M p)) := by
            have hc := congrFun M.cocycle
              (natExt C.π₁ C.π₁₂ C.ρ₁_eq_π₁₂_π₁.symm M.M p)
            simpa only [Function.comp_apply, LinearEquiv.coe_toLinearMap] using hc.symm
    _ = pullbackMap₂₃ C M.M M.φ
          (natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M (M.φ p)) := by
            exact congrArg (pullbackMap₂₃ C M.M M.φ)
              (pullbackMap_natExt C.π₁ C.π₂ C.π₁₂
                C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm M.M M.φ p)
    _ = recoverBottomMapGeneric C M (M.φ p) := rfl

end AbstractMaps

section ModuleFrobeniusEqualizer

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraRealCπ₁

/-- The top inclusion is the generator map of the descent datum. -/
noncomputable def recoverTopMap (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) : π₂s (realC A) M.M :=
  M.delta m

@[simp]
lemma recoverTopMap_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    recoverTopMap A M m = M.φ (oneTmulπ₁ A M.M m) :=
  rfl

/-- The concrete bottom-row inclusion `π₂^* M → ρ₃^* M`, namely
`π₂₃^* φ ∘ π₁₂^*`. -/
noncomputable def recoverBottomMap (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) : ρ₃s (realC A) M.M :=
  recoverBottomMapGeneric (realC A) M x

lemma recoverBottomMap_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    recoverBottomMap A M x = recoverBottomMapGeneric (realC A) M x :=
  rfl

/-- The top-row inclusion lands in the equalizer: `recoverTopMap m` is fixed by
the Frobenius `FM2`. -/
lemma recoverTopMap_mem_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    FM2 (Λ := Λ) A M (recoverTopMap A M m) = recoverTopMap A M m := by
  rw [recoverTopMap_apply, FM2_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, oneTmulπ₁_apply]
  change M.φ
      (baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
        (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M
        ((1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] m)) =
    M.φ ((1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] m)
  rw [baseChangeSemilinearSelfEquiv_tmul, map_one]

/-- Top-row equalizer universal property: every `FM2`-fixed element of `π₂^* M`
is `recoverTopMap m` for a unique `m`. -/
theorem recoverTopMap_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) (hx : FM2 (Λ := Λ) A M x = x) :
    ∃! m : M.M, recoverTopMap A M m = x := by
  -- `M.φ.symm x` is fixed by the `F2`-semilinear self-map.
  have hfix : baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M (M.φ.symm x) = M.φ.symm x := by
    have h1 := hx
    rw [FM2_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply] at h1
    have h2 := congrArg M.φ.symm h1
    rwa [LinearEquiv.symm_apply_apply] at h2
  rw [baseChangeSemilinearSelfEquiv_eq_rTensor _ _ _ M.M (F2Linear (Λ := Λ) A)
    (fun _ => rfl)] at hfix
  obtain ⟨m, hm⟩ := pi1_module_frobenius_equalizer_oneTmul A M.M (M.φ.symm x) hfix
  have hi : Function.Injective (recoverTopMap A M) :=
    M.φ.injective.comp (oneTmulπ₁_injective A M.M)
  exact hi.existsUnique_iff_exists.mpr ⟨m, (M.φ.symm_apply_eq.mp hm).symm⟩

end ModuleFrobeniusEqualizer

section RecoverBottomEqualizer

/-- Bundled generic form of the bottom-row "lands in the equalizer" fact.
For an automorphism `σ` of `R₃` fixing `π₁₂` and `ρ₂`, the Frobenius on
`ρ₃^* M` conjugated through `pullbackMap₂₃` fixes every element in the image of
`recoverBottomMapGeneric`. Proved over an abstract cosimplicial ring `C` so the
concrete `realC` machinery never enters the kernel reduction (which otherwise
triggers a deterministic timeout). -/
lemma recoverBottomMapGeneric_mem_equalizer_genericEquiv {C : CosimplicialRing}
    (σ : C.R₃ ≃+* C.R₃)
    (hσπ₁₂ : RingEquivFixes σ C.π₁₂) (hσρ₂ : RingEquivFixes σ C.ρ₂)
    (M : DescentDatum C) (x : π₂s C M.M) :
    pullbackMap₂₃ C M.M M.φ
        (baseChangeSemilinearSelfEquiv C.ρ₂ σ hσρ₂ M.M
          ((pullbackMap₂₃ C M.M M.φ).symm (recoverBottomMapGeneric C M x))) =
      recoverBottomMapGeneric C M x := by
  -- `σ` fixes the image of `natExt π₂ π₁₂`, since `σ ∘ π₁₂ = π₁₂`.
  have hfix : baseChangeSemilinearSelfEquiv C.ρ₂ σ hσρ₂ M.M
        (natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M x) =
      natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M x := by
    let τ : C.R₂ ≃+* C.R₂ := RingEquiv.refl C.R₂
    have hτπ₂ : RingEquivFixes τ C.π₂ := ⟨rfl⟩
    have hcompat : RingEquivIntertwines τ σ C.π₁₂ := by
      constructor
      simpa [τ] using hσπ₁₂.comp_eq
    let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    have hid : baseChangeSemilinearSelfEquiv C.π₂ τ hτπ₂ M.M x = x := by
      simpa [τ] using
        (baseChangeSemilinearSelfEquiv_eq_rTensor C.π₂ τ hτπ₂ M.M
          (LinearMap.id : C.R₂ →ₗ[C.R₁] C.R₂) (fun _ => rfl) x)
    have hnat := natExt_baseChangeSemilinearSelfEquiv C.π₂ C.π₁₂ τ σ
      C.ρ₂_eq_π₁₂_π₂.symm hτπ₂ hσρ₂ hcompat M.M x
    rw [hid] at hnat
    exact hnat.symm
  unfold recoverBottomMapGeneric
  rw [LinearEquiv.symm_apply_apply, hfix]

/-- Compatibility form of
`recoverBottomMapGeneric_mem_equalizer_genericEquiv` for separate forward and
inverse ring homomorphisms. -/
lemma recoverBottomMapGeneric_mem_equalizer_generic {C : CosimplicialRing}
    (σ σinv : C.R₃ →+* C.R₃) [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hσπ₁₂ : σ.comp C.π₁₂ = C.π₁₂)
    (hσρ₂ : σ.comp C.ρ₂ = C.ρ₂) (hσρ₂i : σinv.comp C.ρ₂ = C.ρ₂)
    (M : DescentDatum C) (x : π₂s C M.M) :
    pullbackMap₂₃ C M.M M.φ
        (baseChangeSemilinearSelf C.ρ₂ σ σinv hσρ₂ hσρ₂i M.M
          ((pullbackMap₂₃ C M.M M.φ).symm (recoverBottomMapGeneric C M x))) =
      recoverBottomMapGeneric C M x := by
  let e := RingHomInvPair.toRingEquiv σ σinv
  change pullbackMap₂₃ C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₂ e ⟨hσρ₂⟩ M.M
        ((pullbackMap₂₃ C M.M M.φ).symm (recoverBottomMapGeneric C M x))) =
    recoverBottomMapGeneric C M x
  exact recoverBottomMapGeneric_mem_equalizer_genericEquiv e
    ⟨hσπ₁₂⟩ ⟨hσρ₂⟩ M x

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- The bottom-row inclusion lands in the equalizer: every `recoverBottomMap x`
is fixed by the Frobenius `FM3`. -/
lemma recoverBottomMap_mem_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    FM3 (Λ := Λ) A M (recoverBottomMap A M x) = recoverBottomMap A M x := by
  rw [recoverBottomMap_apply]
  show FM3 (Λ := Λ) A M (recoverBottomMapGeneric (realC A) M x) =
    recoverBottomMapGeneric (realC A) M x
  simp only [FM3]
  rw [FM3_13_eq_FM3_23, FM3_23_apply]
  exact recoverBottomMapGeneric_mem_equalizer_genericEquiv (F3Equiv (Λ := Λ) A)
    (F3Equiv_fixes_π₁₂ (Λ := Λ) A) (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M x

end RecoverBottomEqualizer

section RecoverDiagramCommutativity

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- On the element `1 ⊗ m`, scalar extension from `π₁^* M` to `ρ₁^* M` is
independent of whether it is taken along `π₁₂` or `π₁₃`. -/
lemma natExt_π₁₂_oneTmulπ₁_eq_natExt_π₁₃_oneTmulπ₁
    (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    natExt (realC A).π₁ (realC A).π₁₂ (realC A).ρ₁_eq_π₁₂_π₁.symm M
        (oneTmulπ₁ A M m) =
      natExt (realC A).π₁ (realC A).π₁₃ (realC A).ρ₁_eq_π₁₃_π₁.symm M
        (oneTmulπ₁ A M m) := by
  rw [oneTmulπ₁_apply, natExt_tmul, natExt_tmul]
  simp only [map_one]

end RecoverDiagramCommutativity

section RecoverBottomUniversalProperty

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local irreducible] baseChangeSemilinearSelfEquiv pullbackMap₂₃

/-- Bottom-row equalizer universal property: every `FM3`-fixed element of
`ρ₃^* M` is `recoverBottomMap x` for a unique `x : π₂^* M`. -/
theorem recoverBottomMap_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (y : ρ₃s (realC A) M.M) (hy : FM3 (Λ := Λ) A M y = y) :
    ∃! x : π₂s (realC A) M.M, recoverBottomMap A M x = y := by
  -- Keep the projections on the same cosimplicial ring as the generic equalizer lemma.
  change DescentDatum (realC A) at M
  let e := pullbackMap₂₃ (realC A) M.M M.φ
  have hy23 : fm3Face23 (Λ := Λ) A M y = y :=
    (DFunLike.congr_fun (FM3_13_eq_FM3_23 (Λ := Λ) A M) y).symm.trans hy
  have hfix : baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
      (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M.M (e.symm y) = e.symm y := by
    apply e.injective
    exact (FM3_23_apply (Λ := Λ) A M y).symm.trans (hy23.trans (e.apply_symm_apply y).symm)
  exact recoverBottomMapGeneric_equalizer_of_natExt (realC A) M y
    (rho2_module_frobenius_equalizer_natExt A M.M (e.symm y) hfix)
    (natExt_π₁₂_injective A M.M)

end RecoverBottomUniversalProperty

section RecoverFinal

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- Commutativity of the left square in the diagram of Lemma 4.1: the two
routes `M → ρ₃^* M` agree, namely `π₁₃^* ∘ (φ ∘ π₁^*) = (π₂₃^* φ ∘ π₁₂^*) ∘
(φ ∘ π₁^*)`.  This is the cocycle condition together with
`natExt_π₁₂_oneTmulπ₁_eq_natExt_π₁₃_oneTmulπ₁`. -/
lemma recoverLeftSquare (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M.M
        (recoverTopMap A M m) =
      recoverBottomMap A M (recoverTopMap A M m) :=
  recoverLeftSquareGeneric (realC A) M (oneTmulπ₁ A M.M m)
    (natExt_π₁₂_oneTmulπ₁_eq_natExt_π₁₃_oneTmulπ₁ A M.M m).symm

/-- Bundled conclusion of Lemma 4.1: the two-row recovery diagram
commutes and both rows are equalizers of `id` against the descended Frobenius.
The vertical maps are `recoverTopMap = φ ∘ π₁^*` (left), `π₁₃^*` (middle and
right); the rows run from `M`/`π₂^* M` through `π₂^* M`/`ρ₃^* M`. -/
structure RecoveryDiagram
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) : Prop where
  /-- The left square commutes. -/
  leftSquare : ∀ m : M.M,
    π₁₃star A M.M (recoverTopMap A M m) = recoverBottomMap A M (recoverTopMap A M m)
  /-- The right squares commute: `π₁₃^* ∘ FM2 = FM3 ∘ π₁₃^*`. -/
  rightSquare : ∀ x : π₂s (realC A) M.M,
    π₁₃star A M.M (FM2 (Λ := Λ) A M x) = FM3 (Λ := Λ) A M (π₁₃star A M.M x)
  /-- The top-row inclusion lands in the equalizer. -/
  topMem : ∀ m : M.M, FM2 (Λ := Λ) A M (recoverTopMap A M m) = recoverTopMap A M m
  /-- The top row is an equalizer: every `FM2`-fixed element of `π₂^* M` is
  `recoverTopMap m` for a unique `m`. -/
  topEqualizer : ∀ x : π₂s (realC A) M.M, FM2 (Λ := Λ) A M x = x →
    ∃! m : M.M, recoverTopMap A M m = x
  /-- The bottom-row inclusion lands in the equalizer. -/
  bottomMem : ∀ x : π₂s (realC A) M.M,
    FM3 (Λ := Λ) A M (recoverBottomMap A M x) = recoverBottomMap A M x
  /-- The bottom row is an equalizer: every `FM3`-fixed element of `ρ₃^* M` is
  `recoverBottomMap x` for a unique `x`. -/
  bottomEqualizer : ∀ y : ρ₃s (realC A) M.M, FM3 (Λ := Λ) A M y = y →
    ∃! x : π₂s (realC A) M.M, recoverBottomMap A M x = y

/-- **Lemma 4.1.** For a real Novikov descent datum `M`, the
two-row recovery diagram commutes and both rows are equalizers. -/
theorem recoveryDiagram
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    RecoveryDiagram (Λ := Λ) A M where
  leftSquare := recoverLeftSquare A M
  rightSquare x := face13_FM2 (Λ := Λ) A M x
  topMem m := recoverTopMap_mem_equalizer (Λ := Λ) A M m
  topEqualizer x hx := recoverTopMap_equalizer (Λ := Λ) A M x hx
  bottomMem x := recoverBottomMap_mem_equalizer (Λ := Λ) A M x
  bottomEqualizer y hy := recoverBottomMap_equalizer (Λ := Λ) A M y hy

-- Compatibility names for the original API.
@[reducible] alias RecoverDDFromIsocData := RecoveryDiagram
alias recoverDDFromIsoc_equalizerLemma := recoveryDiagram

namespace RecoverDDFromIsocData

alias mk := RecoveryDiagram.mk

-- Dot notation requires the old name in the type of the receiver.
variable {A} {M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
variable (h : RecoverDDFromIsocData (Λ := Λ) A M)

/-- Compatibility projection for `RecoveryDiagram.leftSquare`. -/
abbrev leftSquare := RecoveryDiagram.leftSquare h

/-- Compatibility projection for `RecoveryDiagram.rightSquare`. -/
abbrev rightSquare := RecoveryDiagram.rightSquare h

/-- Compatibility projection for `RecoveryDiagram.topMem`. -/
abbrev topMem := RecoveryDiagram.topMem h

/-- Compatibility projection for `RecoveryDiagram.topEqualizer`. -/
abbrev topEqualizer := RecoveryDiagram.topEqualizer h

/-- Compatibility projection for `RecoveryDiagram.bottomMem`. -/
abbrev bottomMem := RecoveryDiagram.bottomMem h

/-- Compatibility projection for `RecoveryDiagram.bottomEqualizer`. -/
abbrev bottomEqualizer := RecoveryDiagram.bottomEqualizer h

end RecoverDDFromIsocData

end RecoverFinal

end Novikov.Descent
