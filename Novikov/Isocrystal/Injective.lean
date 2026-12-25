module

public import Novikov.Isocrystal.Basic -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Equiv -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.BaseChange
public import Novikov.Isocrystal.Injective.Submodule
public import Novikov.Series.Module -- shake: keep (direct API dependency)
public import Novikov.Series.Projective
public import Novikov.Topology.CanonicalModule -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.Flat.Basic

/-!
# Injectivity of Novikov Isocrystals (Proposition 3.7)

By [Proposition 3.7](https://arxiv.org/abs/2402.17852), a Novikov isocrystal `M` over `A`
is constant if it becomes constant after base change along an injection `A ↪ B`.
The Frobenius-limit submodule input (Lemma 3.6) is in `Injective/Submodule.lean`.
-/

public section

open CategoryTheory
open TensorProduct
open Novikov.Miscellany

namespace Novikov
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section NovIsocInjective

universe u v

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

open NovikovIsocrystal (constIsocrystalToRealSeries)

/-- Compatibility name for canonical forward Frobenius compatibility. -/
lemma constIsocrystal_to_realSeries_commutes_frobenius
    {R : Type u} [CommRing R] (N₀ : FiniteProjectiveModule R)
    (x : (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) N₀).M) :
    (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
        ((NovikovIsocrystal.ConstIsocrystal (Λ := Λ) N₀).frobeniusEquiv x) =
      frobenius Λ
        ((constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap x) :=
  NovikovIsocrystal.constIsocrystalToRealSeries_frobenius N₀ x

/-- The map `m ↦ 1 ⊗ m` from `M.M` to `R_B ⊗_{R_A} M.M` is injective when `f : A → B`
is injective (hence `realNovikovSeriesRingHom f` is injective) and `M.M` is flat
over `R_A` (automatic when it is finite projective). -/
lemma one_tensor_injective (M : NovikovIsocrystal (Λ := Λ) A) (hf : Function.Injective f) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
    Function.Injective (fun m : M.M =>
      ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m
        : (RealNovikovSeries B) ⊗[RealNovikovSeries A] M.M)) := by
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  let : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
  have : Module.Flat (RealNovikovSeries A) M.M := inferInstance
  let φ_lin : (RealNovikovSeries A) →ₗ[RealNovikovSeries A] (RealNovikovSeries B) :=
    Algebra.linearMap _ _
  have hφ_inj : Function.Injective φ_lin := by
    change Function.Injective (algebraMap (RealNovikovSeries A) (RealNovikovSeries B))
    exact map_injective f.toAddMonoidHom hf
  have h_rTensor_inj :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M.M) φ_lin hφ_inj
  intro m1 m2 h
  -- Apply `rTensor M.M φ_lin` to `(1 : R_A) ⊗ₜ m`, getting `(1 : R_B) ⊗ₜ m`.
  have h_aux : ∀ m : M.M,
      LinearMap.rTensor M.M φ_lin
        ((1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m) =
        ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m
          : (RealNovikovSeries B) ⊗[RealNovikovSeries A] M.M) := by
    intro m
    rw [LinearMap.rTensor_tmul]
    have h1 : φ_lin (1 : RealNovikovSeries A) = (1 : RealNovikovSeries B) := by
      change (algebraMap _ _) (1 : RealNovikovSeries A) = (1 : RealNovikovSeries B)
      exact map_one _
    rw [h1]
  have h_eq : LinearMap.rTensor M.M φ_lin
      ((1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m1) =
      LinearMap.rTensor M.M φ_lin
        ((1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m2) := by
    rw [h_aux m1, h_aux m2]; exact h
  have h_one_tensor_eq : ((1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m1
      : (RealNovikovSeries A) ⊗[RealNovikovSeries A] M.M) =
      ((1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m2
        : (RealNovikovSeries A) ⊗[RealNovikovSeries A] M.M) :=
    h_rTensor_inj h_eq
  -- Use `(TensorProduct.lid R M.M).symm m = 1 ⊗ m` plus injectivity of `.symm`.
  have h_sym : ∀ m : M.M,
      ((TensorProduct.lid (RealNovikovSeries A) M.M).symm m : _ ⊗[_] M.M) =
        (1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A] m :=
    fun m => TensorProduct.lid_symm_apply m
  have h_via_symm : (TensorProduct.lid (RealNovikovSeries A) M.M).symm m1 =
      (TensorProduct.lid (RealNovikovSeries A) M.M).symm m2 := by
    rw [h_sym m1, h_sym m2]; exact h_one_tensor_eq
  exact (TensorProduct.lid (RealNovikovSeries A) M.M).symm.injective h_via_symm

/-- The constant trivialization carries `m ↦ 1 ⊗ m` to a closed embedding into series. -/
private lemma isClosedEmbedding_baseChange_const (hf : Function.Injective f)
    (N₀ : FiniteProjectiveModule.{u, v} B) (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    (iso : baseChange f M ≅ NovikovIsocrystal.ConstIsocrystal N₀) :
    let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    let : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
    @Topology.IsClosedEmbedding M.M (RealNovikovSeries N₀.M)
      (canonicalTopology (RealNovikovSeries A) M.M) inferInstance
      (fun m => (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
        (iso.hom.toLinearMap ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m))) := by
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  let : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
  have h_alg_closed_emb : Topology.IsClosedEmbedding
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f :
        RealNovikovSeries A → RealNovikovSeries B) := by
    let : TopologicalSpace B := ⊥
    have : DiscreteTopology B := ⟨rfl⟩
    have h_emb : Topology.IsEmbedding (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) :=
      lmap_isEmbedding (Γ := (⊤ : AddSubgroup ℝ)) (R := ℤ)
        (f.toAddMonoidHom.toIntLinearMap) hf
    have h_cl : IsClosed (Set.range (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f)) :=
      realNovikovSeriesRingHom_closed_range f
    exact Topology.IsClosedEmbedding.mk h_emb h_cl
  -- Base change is a closed embedding for the canonical topologies.
  let tM_M : TopologicalSpace M.M :=
    Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) M.M
  let tRB_M : TopologicalSpace ((baseChange f M).M) :=
    Novikov.Miscellany.canonicalTopology (RealNovikovSeries B) _
  have h_ι_cl_emb : @Topology.IsClosedEmbedding M.M ((baseChange f M).M) tM_M tRB_M
      (TensorProduct.mk (RealNovikovSeries A) (RealNovikovSeries B) M.M
        (1 : RealNovikovSeries B)) :=
    Novikov.Miscellany.isClosedEmbedding_baseChange h_alg_closed_emb M.M
  let tCI_M : TopologicalSpace ((NovikovIsocrystal.ConstIsocrystal (Λ := Λ) N₀).M) :=
    Novikov.Miscellany.canonicalTopology (RealNovikovSeries B) _
  -- The isocrystal isomorphism is continuous in both directions.
  have h_iso_hom_cont : @Continuous _ _ tRB_M tCI_M iso.hom.toLinearMap :=
    Novikov.Miscellany.canonicalTopology.continuous_linearMap
      (RealNovikovSeries B) _ _ iso.hom.toLinearMap
  have h_iso_inv_cont : @Continuous _ _ tCI_M tRB_M iso.inv.toLinearMap :=
    Novikov.Miscellany.canonicalTopology.continuous_linearMap
      (RealNovikovSeries B) _ _ iso.inv.toLinearMap
  -- The canonical topology on series over `N₀.M` is the t-adic topology.
  have h_canon_eq : Novikov.Miscellany.canonicalTopology
      (RealNovikovSeries B) (RealNovikovSeries N₀.M) =
      (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) :=
    canonicalTopology_realNovikovSeries_eq (A := B) (M := N₀.M)
  have h_ε_cont :
      @Continuous _ _ tCI_M (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M))
        (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap := by
    rw [← h_canon_eq]
    exact Novikov.Miscellany.canonicalTopology.continuous_linearMap
      (RealNovikovSeries B) _ _ (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
  have h_ε_inv_cont :
      @Continuous _ _ (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) tCI_M
        (constIsocrystalToRealSeries (Λ := Λ) N₀).symm.toLinearMap := by
    rw [← h_canon_eq]
    exact Novikov.Miscellany.canonicalTopology.continuous_linearMap
      (RealNovikovSeries B) _ _ (constIsocrystalToRealSeries (Λ := Λ) N₀).symm.toLinearMap
  -- Build the homeomorphism `R_B ⊗ M.M ≃ₜ R(N₀.M)`.
  let h_homeo :
      @Homeomorph _ _ tRB_M (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) :=
    { toFun := fun x => (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
        (iso.hom.toLinearMap x)
      invFun := fun y => iso.inv.toLinearMap
        ((constIsocrystalToRealSeries (Λ := Λ) N₀).symm.toLinearMap y)
      left_inv := by
        intro x
        change iso.inv.toLinearMap ((constIsocrystalToRealSeries (Λ := Λ) N₀).symm
            ((constIsocrystalToRealSeries (Λ := Λ) N₀) (iso.hom.toLinearMap x))) = x
        rw [LinearEquiv.symm_apply_apply]
        change (iso.inv.toLinearMap.comp iso.hom.toLinearMap) x = x
        change (iso.hom ≫ iso.inv).toLinearMap x = x
        rw [iso.hom_inv_id]; rfl
      right_inv := by
        intro y
        change (constIsocrystalToRealSeries (Λ := Λ) N₀)
          (iso.hom.toLinearMap (iso.inv.toLinearMap
            ((constIsocrystalToRealSeries (Λ := Λ) N₀).symm.toLinearMap y))) = y
        have h : iso.hom.toLinearMap (iso.inv.toLinearMap
            ((constIsocrystalToRealSeries (Λ := Λ) N₀).symm.toLinearMap y)) =
            (constIsocrystalToRealSeries (Λ := Λ) N₀).symm.toLinearMap y := by
          change (iso.hom.toLinearMap.comp iso.inv.toLinearMap) _ = _
          change (iso.inv ≫ iso.hom).toLinearMap _ = _
          rw [iso.inv_hom_id]; rfl
        rw [h]
        exact (constIsocrystalToRealSeries (Λ := Λ) N₀).apply_symm_apply y
      continuous_toFun := h_ε_cont.comp h_iso_hom_cont
      continuous_invFun := h_iso_inv_cont.comp h_ε_inv_cont }
  exact h_homeo.isClosedEmbedding.comp h_ι_cl_emb

/-- Embed the isocrystal as a closed, Frobenius-stable submodule of series over `N₀.M`. -/
private lemma exists_closedEmbedding_baseChange_const (hf : Function.Injective f)
    (N₀ : FiniteProjectiveModule.{u, v} B) (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    (iso : baseChange f M ≅ NovikovIsocrystal.ConstIsocrystal N₀) :
    let : Module A N₀.M := Module.compHom N₀.M f
    ∃ ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries N₀.M,
      Function.Injective ψ ∧ (∀ m, frobenius Λ (ψ m) = ψ (M.frobeniusEquiv m)) ∧
      @Topology.IsClosedEmbedding M.M (RealNovikovSeries N₀.M)
        (canonicalTopology (RealNovikovSeries A) M.M) inferInstance ψ := by
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  let : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
  let : Module A N₀.M := Module.compHom N₀.M f
  let : Module (RealNovikovSeries A) (baseChange f M).M :=
    Module.compHom _ (algebraMap (RealNovikovSeries A) (RealNovikovSeries B))
  let : Module (RealNovikovSeries A) (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) (A := B) N₀).M :=
    Module.compHom _ (algebraMap (RealNovikovSeries A) (RealNovikovSeries B))
  -- Key lemma: (algebraMap R_A R_B a) • s = a • s on RealNovikovSeries N₀.M
  have h_smul_algebraMap (a : RealNovikovSeries A) (s : RealNovikovSeries N₀.M) :
      (algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) • s = a • s := by
    ext d
    have h := novikovSeriesMul_map (A := A) (B := N₀.M) (C := N₀.M)
      (A' := B) (B' := N₀.M) (C' := N₀.M)
      (φa := f.toAddMonoidHom) (φb := AddMonoidHom.id N₀.M) (φc := AddMonoidHom.id N₀.M)
      (α := Novikov.smulAddHom (A := A) (M := N₀.M))
      (α' := Novikov.smulAddHom (A := B) (M := N₀.M))
      (hcompat := by intro a' x; rfl)
      (f := a) (s := s)
      (f' := algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) (s' := s)
      (hf := fun d' => mapRingHom_apply f a d')
      (hs := fun _ => rfl)
      (d := d)
    change (novikovSeriesMul
      (algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) s
        (Novikov.smulAddHom (A := B) (M := N₀.M))) d =
      (novikovSeriesMul a s (Novikov.smulAddHom (A := A) (M := N₀.M))) d
    exact h.symm
  -- (1) Embedding ψ : M.M → RealNovikovSeries N₀.M via flat base change + iso composition.
  have h_embed : ∃ ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries N₀.M,
      Function.Injective ψ ∧
      (∀ m, (frobenius Λ : RealNovikovSeries N₀.M →+ RealNovikovSeries N₀.M) (ψ m) =
        ψ (M.frobeniusEquiv m)) ∧
      (∀ m, ψ m = (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
        (iso.hom.toLinearMap
          ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m))) := by
    -- ι : M.M ↪ (baseChange f M).M via 1 ⊗ -
    let ι (m : M.M) : (baseChange f M).M := (1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m
    have : IsScalarTower (RealNovikovSeries A) (RealNovikovSeries A) (RealNovikovSeries B) := by
      refine ⟨fun x y z => ?_⟩
      calc
        ((x * y) • z) = (algebraMap (RealNovikovSeries A) (RealNovikovSeries B) (x * y)) * z := rfl
        _ = ((algebraMap _ _ x * algebraMap _ _ y)) * z := by rw [map_mul _]
        _ = (algebraMap _ _ x) * ((algebraMap _ _ y) * z) := by rw [mul_assoc]
        _ = x • ((algebraMap _ _ y) * z) := by rw [← Algebra.smul_def]
        _ = x • (y • z) := by rw [← Algebra.smul_def]
    have : IsScalarTower (RealNovikovSeries A) (RealNovikovSeries A) M.M :=
      ⟨fun x y z => (smul_smul x y z).symm⟩
    have : CompatibleSMul (RealNovikovSeries A) (RealNovikovSeries A) (RealNovikovSeries B) M.M :=
      TensorProduct.CompatibleSMul.isScalarTower (R := RealNovikovSeries A)
        (R' := RealNovikovSeries A) (M := RealNovikovSeries B) (N := M.M)
    have h_ι_smul (a : RealNovikovSeries A) (m : M.M) : ι (a • m) = a • ι m := by
      dsimp [ι]
      calc
        (1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] (a • m) =
            (a • (1 : RealNovikovSeries B)) ⊗ₜ[RealNovikovSeries A] m := by
          rw [← TensorProduct.smul_tmul (r := a) (m := (1 : RealNovikovSeries B)) (n := m)]
        _ = a • ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m) := by
          rw [← TensorProduct.smul_tmul' (r := a) (m := (1 : RealNovikovSeries B)) (n := m)]
    have h_ι_add (x y : M.M) : ι (x + y) = ι x + ι y := by
      dsimp [ι]
      exact TensorProduct.tmul_add (R := RealNovikovSeries A) (M := RealNovikovSeries B)
        (N := M.M) (m := 1) (n₁ := x) (n₂ := y)
    -- ψ as function: ι → iso.hom → constIsocrystalToRealSeries
    let ψ_fun (m : M.M) : RealNovikovSeries N₀.M :=
      (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap (iso.hom.toLinearMap (ι m))
    have h_ψ_smul (a : RealNovikovSeries A) (m : M.M) : ψ_fun (a • m) = a • ψ_fun m := by
      dsimp [ψ_fun]
      rw [h_ι_smul]
      have h1 : iso.hom.toLinearMap (a • ι m) = a • iso.hom.toLinearMap (ι m) := by
        calc
          iso.hom.toLinearMap (a • ι m) =
              iso.hom.toLinearMap
                ((algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) • ι m) := rfl
          _ = (algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) •
              iso.hom.toLinearMap (ι m) := by
            rw [iso.hom.toLinearMap.map_smul]
          _ = a • iso.hom.toLinearMap (ι m) := rfl
      rw [h1]
      calc
        (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
          (a • iso.hom.toLinearMap (ι m)) =
          (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
            ((algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) •
              iso.hom.toLinearMap (ι m)) :=
          rfl
        _ = (algebraMap (RealNovikovSeries A) (RealNovikovSeries B) a) •
            (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
              (iso.hom.toLinearMap (ι m)) := by
          rw [(constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap.map_smul]
        _ = a • (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
              (iso.hom.toLinearMap (ι m)) := by
          rw [h_smul_algebraMap]
    let ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries N₀.M :=
    { toFun := ψ_fun
      map_add' := by
        intro x y
        dsimp [ψ_fun]
        rw [h_ι_add]
        simp [map_add]
      map_smul' := h_ψ_smul
    }
    refine ⟨ψ, ?_, ?_, fun _ => rfl⟩
    · -- Injectivity: composition of injective maps.
      have hι_inj : Function.Injective ι := by
        -- ι = TensorProduct.mk R_A R_B M.M 1, which is injective by one_tensor_injective
        intro x y h
        apply one_tensor_injective f M hf
        change ι x = ι y
        exact h
      have hiso_inj : Function.Injective iso.hom.toLinearMap := by
        -- iso.hom is an isomorphism, so iso.inv is a left inverse
        have h_left_inv : ∀ z, iso.inv.toLinearMap (iso.hom.toLinearMap z) = z := by
          intro z
          calc
            iso.inv.toLinearMap (iso.hom.toLinearMap z) =
                (iso.inv.toLinearMap.comp iso.hom.toLinearMap) z := rfl
            _ = (iso.hom ≫ iso.inv).toLinearMap z := rfl
            _ = (CategoryStruct.id (baseChange f M)).toLinearMap z := by
              rw [iso.hom_inv_id]
            _ = z := rfl
        intro x y h
        calc
          x = iso.inv.toLinearMap (iso.hom.toLinearMap x) := (h_left_inv x).symm
          _ = iso.inv.toLinearMap (iso.hom.toLinearMap y) := by rw [h]
          _ = y := h_left_inv y
      have hconst_inj : Function.Injective
          (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap :=
        (constIsocrystalToRealSeries (Λ := Λ) N₀).injective
      -- ψ_fun = constIsocrystalToRealSeries.toLinearMap ∘ iso.hom.toLinearMap ∘ ι
      have hψ_inj : Function.Injective ψ_fun :=
        hconst_inj.comp (hiso_inj.comp hι_inj)
      exact hψ_inj
    · -- Frobenius commutativity:
      --   ψ (M.frobeniusEquiv m) = equiv (iso.hom (1 ⊗ M.frobeniusEquiv m))
      --              = equiv (iso.hom (φ_B 1 ⊗ M.frobeniusEquiv m))    -- φ_B 1 = 1
      --              = equiv (iso.hom ((baseChange f M).frobeniusEquiv (1 ⊗ m)))
      --              = equiv ((ConstIsocrystal N₀).frobeniusEquiv (iso.hom (1 ⊗ m)))
      --              = frobenius Λ (equiv (iso.hom (1 ⊗ m)))
      --              = frobenius Λ (ψ m).
      intro m
      -- Step: 1 ⊗ M.frobeniusEquiv m = (baseChange f M).frobeniusEquiv (1 ⊗ m).
      have h_ι_F : ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] (M.frobeniusEquiv m)
          : (baseChange f M).M) =
          (baseChange f M).frobeniusEquiv
            ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m) := by
        rw [baseChange_F_tmul]
        congr 1
        exact (map_one (frobeniusRingHom (Λ := Λ) (A := B))).symm
      -- Step: iso.hom intertwines frobeniusEquiv.
      have h_iso_F := iso.hom.commute_frobenius
        ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m)
      -- Assemble.
      change frobenius Λ ((constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
          (iso.hom.toLinearMap ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m))) =
        (constIsocrystalToRealSeries (Λ := Λ) N₀).toLinearMap
          (iso.hom.toLinearMap
            ((1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] (M.frobeniusEquiv m)))
      rw [h_ι_F, ← h_iso_F, ← constIsocrystal_to_realSeries_commutes_frobenius (Λ := Λ)]
  obtain ⟨ψ, hψ_inj, hψ_frob, hψ_char⟩ := h_embed
  refine ⟨ψ, hψ_inj, hψ_frob, ?_⟩
  rw [funext hψ_char]
  exact isClosedEmbedding_baseChange_const f hf N₀ M iso

/--
Proposition 3.7: If `f : A → B` is an injective
ring homomorphism and the base change of a Novikov isocrystal `M` to `B`
is the constant isocrystal of a finite projective `B`-module `N₀`,
then `M` is itself a constant isocrystal of some finite projective `A`-module.
-/
lemma nov_isoc_injective (hf : Function.Injective f) (M : NovikovIsocrystal (Λ := Λ) A)
    (N₀ : FiniteProjectiveModule B)
    (iso : baseChange f M ≅ NovikovIsocrystal.ConstIsocrystal N₀) :
    ∃ (M₀ : FiniteProjectiveModule A), Nonempty (M ≅ NovikovIsocrystal.ConstIsocrystal M₀) := by
  let : Module A N₀.M := Module.compHom N₀.M f
  let tM_M : TopologicalSpace M.M :=
    Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) M.M
  -- (1) Embed `M` into series using the constant trivialization after base change.
  obtain ⟨ψ, hψ_inj, hψ_frob, hψ_closed⟩ := exists_closedEmbedding_baseChange_const f hf N₀ M iso
  -- (2) The image of `ψ` as an `A`-submodule of `RealNovikovSeries N₀.M`.
  let M_img_A : Submodule A (RealNovikovSeries N₀.M) :=
    (LinearMap.range ψ).restrictScalars A
  -- (3) The image satisfies the Frobenius-limit hypothesis (closed + F-stable + shift-stable).
  have h_hyp : FrobeniusLimitHyp (Λ := Λ) M_img_A := {
    closed := hψ_closed.isClosed_range
    stable_F := by
      -- For `s = ψ m`, `F s = F (ψ m) = ψ (frobeniusEquiv m) ∈ image`.
      rintro s ⟨m, hm⟩
      exact ⟨M.frobeniusEquiv m, by rw [← hψ_frob m, hm]⟩
    stable_shift := by
      -- For `s = ψ m`, `t^d • s = t^d • ψ m = ψ (t^d • m) ∈ image`.
      rintro d s ⟨m, hm⟩
      exact ⟨(novikovMonomial (1 : A)
        (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩) : RealNovikovSeries A) • m,
        by rw [ψ.map_smul, hm]⟩
  }
  -- (4) Apply `frobenius_limit` to get `M_img_A = submoduleSeries (constantTermSubmodule M_img_A)`.
  have h_decomp : M_img_A = submoduleSeries (constantTermSubmodule M_img_A) :=
    frobenius_limit (Λ := Λ) M_img_A h_hyp
  -- (5) `M_zero := constantTermSubmodule M_img_A` is a finite projective `A`-submodule of `N₀.M`.
  let M_zero : Submodule A N₀.M := constantTermSubmodule M_img_A
  -- (5a) The `R_A`-linear lift `RealNovikovSeries M_zero → RealNovikovSeries N₀.M`
  -- induced by the inclusion `M_zero ↪ N₀.M`.
  let liftMap : RealNovikovSeries M_zero →ₗ[RealNovikovSeries A] RealNovikovSeries N₀.M :=
    lmapNovikov (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) M_zero.subtype
  have h_liftMap_inj : Function.Injective liftMap :=
    lmap_injective (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) M_zero.subtype
      M_zero.injective_subtype
  -- (5b) `range ψ = range liftMap` as `R_A`-submodules of `RealNovikovSeries N₀.M`.
  have h_ranges_eq : LinearMap.range ψ = LinearMap.range liftMap := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      have h_mem : ψ m ∈ submoduleSeries M_zero := by
        have h_ψm : ψ m ∈ M_img_A := by
          change ψ m ∈ (LinearMap.range ψ).restrictScalars A
          exact ⟨m, rfl⟩
        rw [h_decomp] at h_ψm
        exact h_ψm
      let t_val : (Unit → (⊤ : AddSubgroup ℝ)) → M_zero :=
        fun d => ⟨(ψ m).val d, h_mem d⟩
      have h_t_nov : isNovikovSeries t_val :=
        is_novikov_series_of_subset (ψ m).prop
          (fun d hd_lift => fun h_orig => hd_lift (Subtype.ext h_orig))
      refine ⟨⟨t_val, h_t_nov⟩, ?_⟩
      ext d
      rfl
    · rintro _ ⟨t, rfl⟩
      have h_mem_sub : liftMap t ∈ submoduleSeries M_zero :=
        fun d => (t.val d).property
      have h_mem_M_img : liftMap t ∈ M_img_A := by
        rw [h_decomp]; exact h_mem_sub
      exact h_mem_M_img
  -- (5c) Build iso `M.M ≃ₗ[R_A] RealNovikovSeries M_zero` via `range ψ = range liftMap`.
  let φ : M.M ≃ₗ[RealNovikovSeries A] RealNovikovSeries M_zero :=
    (LinearEquiv.ofInjective ψ hψ_inj).trans
      ((LinearEquiv.ofEq _ _ h_ranges_eq).trans
        (LinearEquiv.ofInjective liftMap h_liftMap_inj).symm)
  -- Key identity: liftMap ∘ φ = ψ, by construction of φ.
  have h_liftMap_phi : ∀ m : M.M, liftMap (φ m) = ψ m := by
    intro m
    have h1 : (LinearEquiv.ofInjective liftMap h_liftMap_inj) (φ m) =
        ⟨ψ m, by rw [← h_ranges_eq]; exact ⟨m, rfl⟩⟩ := by
      apply (LinearEquiv.ofInjective liftMap h_liftMap_inj).symm.injective
      simp [φ]; rfl
    have h2 : liftMap (φ m) =
        ((LinearEquiv.ofInjective liftMap h_liftMap_inj) (φ m) : RealNovikovSeries N₀.M) := rfl
    rw [h2, h1]
  -- (5d) Transport finiteness and projectivity through `φ`.
  have : Module.Finite (RealNovikovSeries A) (RealNovikovSeries M_zero) :=
    Module.Finite.equiv φ
  have : Module.Projective (RealNovikovSeries A) (RealNovikovSeries M_zero) :=
    Module.Projective.of_equiv φ
  -- (5e) Prove that canonical R_A-topology on R(M_zero) equals the t-adic topology.
  -- Step (II): t-adic topology = subspace topology induced by `liftMap`.
  have h_liftMap_ind_top :
      TopologicalSpace.induced (liftMap : RealNovikovSeries M_zero → RealNovikovSeries N₀.M)
        (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) =
      (inferInstance : TopologicalSpace (RealNovikovSeries M_zero)) := by
    have h_emb : Topology.IsEmbedding
        (liftMap : RealNovikovSeries M_zero → RealNovikovSeries N₀.M) :=
      lmap_isEmbedding (Γ := (⊤ : AddSubgroup ℝ)) (M_zero.subtype) M_zero.injective_subtype
    exact ((Topology.isInducing_iff (f := liftMap)).mp h_emb.isInducing).symm
  -- Step (I): canonical R_A-topology on M.M = subspace topology induced by ψ from R(N₀.M).
  have h_canon_M_eq_induced_ψ : tM_M =
      TopologicalSpace.induced (ψ : M.M → RealNovikovSeries N₀.M)
        (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) :=
    (Topology.isInducing_iff (f := ψ)).mp hψ_closed.isInducing
  -- (I-a) Transfer through φ: canonical R_A on R(M_zero) = induced liftMap (t-adic).
  --   ψ ∘ φ.symm = liftMap  (since ψ = liftMap ∘ φ, and φ.symm inverts φ).
  --   So canonical R_A R(M_zero) = induced liftMap τ = t-adic on R(M_zero) [by h_liftMap_ind_top].
  have h_canon_RMzero_eq_induced_liftMap :
      Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) (RealNovikovSeries M_zero) =
      TopologicalSpace.induced (liftMap : RealNovikovSeries M_zero → RealNovikovSeries N₀.M)
        (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) := by
    calc
      Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) (RealNovikovSeries M_zero) =
          TopologicalSpace.induced (φ.symm : RealNovikovSeries M_zero → M.M)
            (Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) M.M) :=
        (Novikov.Miscellany.canonicalTopology_linearEquiv φ.symm)
      _ = TopologicalSpace.induced (φ.symm : RealNovikovSeries M_zero → M.M)
          (tM_M) := rfl
      _ = TopologicalSpace.induced (φ.symm : RealNovikovSeries M_zero → M.M)
          (TopologicalSpace.induced (ψ : M.M → RealNovikovSeries N₀.M)
            (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M))) := by
        rw [h_canon_M_eq_induced_ψ]
      _ = TopologicalSpace.induced (ψ ∘ (φ.symm : RealNovikovSeries M_zero → M.M))
          (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) := by rw [induced_compose]
      _ = TopologicalSpace.induced (liftMap : RealNovikovSeries M_zero → RealNovikovSeries N₀.M)
          (inferInstance : TopologicalSpace (RealNovikovSeries N₀.M)) := by
        congr 1
        funext z
        calc
          (ψ ∘ (φ.symm : RealNovikovSeries M_zero → M.M)) z = ψ (φ.symm z) := rfl
          _ = liftMap (φ (φ.symm z)) := (h_liftMap_phi (φ.symm z)).symm
          _ = liftMap z := by rw [φ.apply_symm_apply z]
  -- Combine (I-a) and (II): canonical R_A = t-adic on R(M_zero).
  have h_canon_eq_tadic :
      Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) (RealNovikovSeries M_zero) =
      (inferInstance : TopologicalSpace (RealNovikovSeries M_zero)) := by
    rw [h_canon_RMzero_eq_induced_liftMap, h_liftMap_ind_top]
  -- Final step: for any R_A-linear functional g, it is continuous in the canonical topology
  -- (by definition of canonical topology), hence in the t-adic topology (by equality).
  have h_canonical : ∀ (g : RealNovikovSeries M_zero →ₗ[RealNovikovSeries A]
      RealNovikovSeries A), Continuous g := by
    intro g
    have h_canon_cont : @Continuous _ _
        (Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) (RealNovikovSeries M_zero))
        (Novikov.Miscellany.canonicalTopology (RealNovikovSeries A) (RealNovikovSeries A))
        g :=
      Novikov.Miscellany.canonicalTopology.continuous_linearMap (RealNovikovSeries A)
        (RealNovikovSeries M_zero) (RealNovikovSeries A) g
    have h_canon_self : Novikov.Miscellany.canonicalTopology (RealNovikovSeries A)
        (RealNovikovSeries A) = (inferInstance : TopologicalSpace (RealNovikovSeries A)) :=
      Novikov.Miscellany.canonicalTopology_self_eq (A := RealNovikovSeries A)
    rw [h_canon_eq_tadic, h_canon_self] at h_canon_cont
    exact h_canon_cont
  obtain ⟨h_M_zero_fin, h_M_zero_proj⟩ := projective_of_realNovikovSeries h_canonical
  have := h_M_zero_fin
  have := h_M_zero_proj
  let M₀ : FiniteProjectiveModule A := ⟨M_zero⟩
  refine ⟨M₀, ⟨?_⟩⟩
  -- (6) Construct iso `M ≅ ConstIsocrystal M₀`.
  haveI : Module.FinitePresentation A M_zero :=
    Module.finitePresentation_of_projective A M_zero
  -- (6a) R_A-linear iso `(ConstIsocrystal M₀).M = R_A ⊗[A] M_zero ≃ R(M_zero)`.
  let ε : (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) (A := A) M₀).M
      ≃ₗ[RealNovikovSeries A] RealNovikovSeries M_zero :=
    constIsocrystalToRealSeries (Λ := Λ) M₀
  -- (6b) Compose to get `Φ : M.M ≃ₗ[R_A] (ConstIsocrystal M₀).M`.
  let Φ : M.M ≃ₗ[RealNovikovSeries A]
      (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) (A := A) M₀).M :=
    φ.trans ε.symm
  -- (6c) `liftMap` commutes with `frobenius`: both act coefficient-wise.
  have h_liftMap_frob : ∀ x : RealNovikovSeries M_zero,
      liftMap (frobenius Λ x) = frobenius Λ (liftMap x) := by
    intro x; ext d
    change (M_zero.subtype) ((frobenius Λ x).val d) =
      (M_zero.subtype) (x.val (fun _ : Unit => ⟨(d () : ℝ) / Λ, AddSubgroup.mem_top _⟩))
    rw [frobenius_apply_val]
  -- (6d) See `h_liftMap_phi` above.
  -- (6e) `φ` commutes with Frobenius via `liftMap` injectivity.
  have h_phi_frob : ∀ m : M.M, φ (M.frobeniusEquiv m) = frobenius Λ (φ m) := by
    intro m
    apply h_liftMap_inj
    rw [h_liftMap_frob, h_liftMap_phi, h_liftMap_phi, hψ_frob]
  -- (6f) `Φ` commutes with `frobeniusEquiv`.
  have h_Φ_frob : ∀ m : M.M,
      (NovikovIsocrystal.ConstIsocrystal (Λ := Λ) (A := A) M₀).frobeniusEquiv (Φ m) =
        Φ (M.frobeniusEquiv m) := by
    intro m
    apply ε.injective
    change (constIsocrystalToRealSeries (Λ := Λ) M₀).toLinearMap _ = _
    rw [constIsocrystal_to_realSeries_commutes_frobenius]
    change frobenius Λ (ε (ε.symm (φ m))) = ε (ε.symm (φ (M.frobeniusEquiv m)))
    rw [ε.apply_symm_apply, ε.apply_symm_apply, h_phi_frob]
  -- (6g) Assemble the categorical iso; inverse compatibility is automatic.
  exact NovikovIsocrystal.isoOfLinearEquiv Φ h_Φ_frob

/-- Constantness descends along an injective coefficient map. -/
lemma nov_isoc_injective_isConstant (hf : Function.Injective f)
    (M : NovikovIsocrystal (Λ := Λ) A)
    (hM : (baseChange f M).IsConstant) : M.IsConstant := by
  obtain ⟨N₀, ⟨e⟩⟩ := hM
  exact nov_isoc_injective f hf M N₀ e

end NovIsocInjective

end Novikov
