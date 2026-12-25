module

public import Novikov.Isocrystal.Basic -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Equiv -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.BaseChange
import Novikov.Isocrystal.Injective.Submodule
import Novikov.Series.Basic -- shake: keep (extensionality on exponent vectors)
import Novikov.Series.Ring -- shake: keep (coefficient maps)
public import Novikov.Series.Frobenius -- shake: keep (Frobenius on series)
import Novikov.Series.Module -- shake: keep (linear maps on series)
import Novikov.Series.Multiplication -- shake: keep (naturality of the scalar action)
public import Novikov.Series.OneVar -- shake: keep (filtration topology)
public import Novikov.Series.OneVar.Basic -- shake: keep (real series)
import Novikov.Series.Projective
public import Novikov.Topology.CanonicalModule -- shake: keep (canonical topology)
import Novikov.LinearAlgebra.BaseChange -- shake: keep (semilinear universal property)
import Novikov.LinearAlgebra.Projective.Basic -- shake: keep (finite projective modules)

/-!
# Descent of constant isocrystals along injections

By [Proposition 3.7](https://arxiv.org/abs/2402.17852), a Novikov isocrystal over `A` is
constant if it becomes constant after base change along an injection `A ↪ B`.

* `NovikovIsocrystal.isConstant_of_isClosedEmbedding` gives a criterion in terms of a
  Frobenius-equivariant closed embedding into module-valued series.
* `NovikovIsocrystal.IsConstant.of_baseChange` applies the criterion to the map obtained
  from a constant trivialization after extending scalars.
-/

public section

open CategoryTheory TensorProduct
open Novikov.LinearAlgebra Novikov.Topology

namespace Novikov.NovikovIsocrystal

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)] {A B : Type u} [CommRing A] [CommRing B]
variable {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}

/-- An isocrystal is constant if it embeds as a closed Frobenius-stable submodule of
module-valued series, with Frobenius acting on exponents only. The coefficient module
need not be finite or projective. -/
theorem isConstant_of_isClosedEmbedding {N : Type v} [AddCommGroup N] [Module A N]
    (ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries N)
    (hψ : @Topology.IsClosedEmbedding M.M (RealNovikovSeries N)
      (canonicalTopology (RealNovikovSeries A) M.M) inferInstance ψ)
    (hF : ∀ m, frobenius Λ (ψ m) = ψ (M.frobeniusEquiv m)) : IsConstant.{u, v} M := by
  let : TopologicalSpace M.M := canonicalTopology (RealNovikovSeries A) M.M
  let S := (LinearMap.range ψ).restrictScalars A
  let P := constantTermSubmodule S
  have hS : FrobeniusLimitHyp (Λ := Λ) S := {
    closed := hψ.isClosed_range
    stable_F := by
      rintro _ ⟨m, rfl⟩
      exact ⟨M.frobeniusEquiv m, (hF m).symm⟩
    stable_shift d s hs := (LinearMap.range ψ).smul_mem _ hs
  }
  -- The coefficient inclusion and ψ have the same image by the Frobenius limit theorem.
  let ι : RealNovikovSeries P →ₗ[RealNovikovSeries A] RealNovikovSeries N :=
    lmapNovikov (⊤ : AddSubgroup ℝ) P.subtype
  have hι : Topology.IsClosedEmbedding ι :=
    isClosedEmbedding_map (Γ := (⊤ : AddSubgroup ℝ)) P.subtype.toAddMonoidHom P.injective_subtype
  have hrange : LinearMap.range ψ = LinearMap.range ι := by
    ext s
    change s ∈ S ↔ s ∈ LinearMap.range ι
    rw [frobenius_limit (Λ := Λ) S hS]
    exact mem_submoduleSeries_iff_mem_range
  let e := (LinearEquiv.ofInjective ψ hψ.injective).trans
    ((LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofInjective ι hι.injective).symm)
  have he (m : M.M) : ι (e m) = ψ m := by
    change ((LinearEquiv.ofInjective ι hι.injective) (e m)).val = ψ m
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  -- Both topologies on series over P are induced from the same ambient space.
  have hcomp : ψ ∘ e.symm = ι := by
    funext s
    rw [Function.comp_apply, ← he, e.apply_symm_apply]
  have htop : canonicalTopology (RealNovikovSeries A) (RealNovikovSeries P) =
      (inferInstance : TopologicalSpace (RealNovikovSeries P)) := by
    rw [canonicalTopology_linearEquiv e.symm, hψ.isInducing.eq_induced, induced_compose,
      hcomp, ← hι.isInducing.eq_induced]
  have : Module.Finite (RealNovikovSeries A) (RealNovikovSeries P) := Module.Finite.equiv e
  have : Module.Projective (RealNovikovSeries A) (RealNovikovSeries P) :=
    Module.Projective.of_equiv e
  obtain ⟨hfin, hproj⟩ := projective_of_realNovikovSeries (A := A) (M := P) fun g => by
    have h := canonicalTopology.continuous_linearMap (RealNovikovSeries A) _ _ g
    rwa [htop, canonicalTopology_self_eq] at h
  let P₀ : FiniteProjectiveModule A := { M := P }
  -- Transport Frobenius across the identification with series over P.
  have heF (m : M.M) : frobenius Λ (e m) = e (M.frobeniusEquiv m) := by
    apply hι.injective
    have h (s : RealNovikovSeries P) : ι (frobenius Λ s) = frobenius Λ (ι s) :=
      (frobenius_comp_map (Λ := Λ) P.subtype.toAddMonoidHom s).symm
    rw [h, he, he, hF]
  let ε := constIsocrystalToRealSeries (Λ := Λ) P₀
  refine ⟨P₀, ⟨isoOfLinearEquiv (e.trans ε.symm) fun m => ?_⟩⟩
  change (ConstIsocrystal (Λ := Λ) P₀).frobeniusEquiv (ε.symm (e m)) =
    ε.symm (e (M.frobeniusEquiv m))
  rw [← heF]
  exact (constIsocrystalToRealSeries_symm_frobenius P₀ (e m)).symm

/-- Constantness descends along an injective map of coefficient rings. -/
theorem IsConstant.of_baseChange {f : A →+* B} (hf : Function.Injective f)
    (hM : IsConstant.{u, v} (Novikov.baseChange f M)) : IsConstant.{u, v} M := by
  obtain ⟨P, ⟨i⟩⟩ := hM
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  let : Module A P.M := Module.compHom P.M f
  let q := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f
  let e := (isoToLinearEquiv i).trans (constIsocrystalToRealSeries (Λ := Λ) P)
  -- Restrict the trivialization along the unit of scalar extension.
  let g : M.M →ₛₗ[q] RealNovikovSeries P.M := (baseChangeHomEquiv q).symm e.toLinearMap
  have hsmul (a : RealNovikovSeries A) (s : RealNovikovSeries P.M) : q a • s = a • s := by
    refine NovikovSeries.ext fun d => ?_
    exact (NovikovSeries.convolution_map (A := A) (B := P.M) (C := P.M)
      (A' := B) (B' := P.M) (C' := P.M)
      (φa := f.toAddMonoidHom) (φb := AddMonoidHom.id P.M) (φc := AddMonoidHom.id P.M)
      (α := Novikov.smulAddHom (A := A) (M := P.M))
      (α' := Novikov.smulAddHom (A := B) (M := P.M))
      (hcompat := fun _ _ => rfl) (f := a) (s := s) (f' := q a) (s' := s)
      (hf := fun d' => mapRingHom_apply f a d') (hs := fun _ => rfl) (d := d)).symm
  let ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries P.M :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a m => (g.map_smulₛₗ a m).trans (hsmul a (g m)) }
  apply isConstant_of_isClosedEmbedding ψ
  · let : TopologicalSpace M.M := canonicalTopology (RealNovikovSeries A) M.M
    let : TopologicalSpace (Novikov.baseChange f M).M := canonicalTopology (RealNovikovSeries B) _
    have hq : Topology.IsClosedEmbedding q :=
      isClosedEmbedding_map (Γ := (⊤ : AddSubgroup ℝ)) f.toAddMonoidHom hf
    have he : Topology.IsClosedEmbedding e := by
      refine ⟨⟨⟨?_⟩, e.injective⟩, ?_⟩
      · exact (canonicalTopology_linearEquiv e).trans
          (congrArg (TopologicalSpace.induced ⇑e)
            (canonicalTopology_realNovikovSeries_eq (A := B)))
      · rw [Set.range_eq_univ.mpr e.surjective]
        exact isClosed_univ
    exact he.comp (isClosedEmbedding_baseChange hq M.M)
  · intro m
    let x : (Novikov.baseChange f M).M := (1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] m
    have hx : (Novikov.baseChange f M).frobeniusEquiv x =
        (1 : RealNovikovSeries B) ⊗ₜ[RealNovikovSeries A] M.frobeniusEquiv m := by
      dsimp only [x]
      rw [baseChange_frobeniusEquiv_tmul, map_one]
    change frobenius Λ (constIsocrystalToRealSeries (Λ := Λ) P (isoToLinearEquiv i x)) = _
    rw [← constIsocrystalToRealSeries_frobenius, isoToLinearEquiv_commute_frobenius, hx]
    rfl

end Novikov.NovikovIsocrystal
