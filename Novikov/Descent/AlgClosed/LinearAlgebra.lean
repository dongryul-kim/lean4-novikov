module

public import Novikov.Descent.RecoverDDFromIsoc
public import Novikov.Isocrystal.Field
public import Novikov.Series.Module -- shake: keep (direct API dependency)
public import Novikov.Series.Restrict -- shake: keep (direct API dependency)
import Mathlib.Tactic.Ring

/-!
# Linear algebra for algebraically closed Novikov descent

This file develops the coefficient-extraction and block-coordinate linear
algebra used by the algebraically closed descent proof.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract Matrix
open scoped BigOperators

namespace Novikov.Descent

universe u

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {K : Type u} [Field K]

open NovikovIsocrystal

/-- The `K`-algebra structure on the two-variable Novikov ring given by constant series. -/
noncomputable local instance instAlgebraR₂RealC : Algebra K (realC K).R₂ := Novikov.novikovAlgebra

private lemma F2_eigen_coeff (c : K) (x : (realC K).R₂)
    (h : x = (algebraMap K (realC K).R₂ c) * F2 (Λ := Λ) K x)
    (d : Fin 2 → ↥(⊤ : AddSubgroup ℝ)) :
    x.val d = c * x.val (scaleCoordinate (Λ := Λ) (1 : Fin 2) d) := by
  have h' : x = c • (F2 (Λ := Λ) K x) := by
    simpa [Algebra.smul_def] using h
  have hv := congrFun (congrArg Subtype.val h') d
  rw [hv]
  change c * (F2 (Λ := Λ) K x).val d = _
  rfl

/-- A nonzero `F₂`-eigenvector with constant eigenvalue has no support on
exponents whose second coordinate is nonzero. -/
lemma F2_eigen_vanish_of_second_ne_zero (c : K) (x : (realC K).R₂)
    (h : x = (algebraMap K (realC K).R₂ c) * F2 (Λ := Λ) K x)
    {d : Fin 2 → ↥(⊤ : AddSubgroup ℝ)} (hd1 : d 1 ≠ 0) :
    x.val d = 0 :=
  coordinateFrobenius_vanish_of_scale_preserves_nonzero (Λ := Λ) (1 : Fin 2) x.prop
    (fun d hd => by rw [F2_eigen_coeff (Λ := Λ) c x h d, hd, mul_zero]) hd1

/-- If a nonzero element of `R₂` satisfies `x = c F₂(x)` for a constant unit
`c : Kˣ`, then `c = 1`. -/
lemma F2_eigen_constant_scalar_eq_one (c : Kˣ) (x : (realC K).R₂)
    (hx : x ≠ 0)
    (h : x = (algebraMap K (realC K).R₂ (c : K)) * F2 (Λ := Λ) K x) :
    c = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, x.val d ≠ 0 := by
    by_contra hno
    apply hx
    apply NovikovSeries.ext
    intro d
    by_cases hxd : x.val d = 0
    · exact hxd
    · exact (hno ⟨d, hxd⟩).elim
  have hd1 : d 1 = 0 := by
    by_contra hd1
    exact hd (F2_eigen_vanish_of_second_ne_zero (Λ := Λ) (c : K) x h hd1)
  have hscale : scaleCoordinate (Λ := Λ) (1 : Fin 2) d = d := by
    funext i
    by_cases hi : i = (1 : Fin 2)
    · subst i
      apply Subtype.ext
      have hd1real : (d 1 : ℝ) = 0 := by simpa using congrArg Subtype.val hd1
      simp [scaleCoordinate, hd1real]
    · simp [scaleCoordinate, hi]
  have hc := F2_eigen_coeff (Λ := Λ) (c : K) x h d
  rw [hscale] at hc
  have heq : (c : K) * x.val d = 1 * x.val d := by
    rw [← hc]
    simp
  apply Units.ext
  exact mul_right_cancel₀ hd heq

/-- A nonzero `F₂`-fixed element of `R₂` is a unit: by the `π₁` equalizer it
comes from a nonzero one-variable Novikov series, hence from a unit. -/
lemma F2_fixed_nonzero_isUnit (x : (realC K).R₂) (hx : x ≠ 0)
    (h : F2 (Λ := Λ) K x = x) : IsUnit x := by
  obtain ⟨y, hy⟩ := novikovCosimplicialRing_frobenius_equalizer_π₁ (Λ := Λ) K x h
  have hyne : y ≠ 0 := by
    intro hy0
    apply hx
    rw [hy, hy0, map_zero]
  have hyunit : IsUnit y := by
    change IsUnit (show RealNovikovSeries K from y)
    exact isUnit_iff_ne_zero.mpr hyne
  rw [hy]
  exact hyunit.map (realC K).π₁

/-- Extract the coefficient series in the second variable at first exponent `0`. -/
noncomputable def extractTDegreeZero (y : (realC K).R₂) : RealNovikovSeries K :=
  Novikov.restrictSecondAxis y

@[simp] lemma extract_t_degree_zero_apply (y : (realC K).R₂)
    (d : Unit → ↥(⊤ : AddSubgroup ℝ)) :
    extractTDegreeZero y d =
      y.val (fun i : Fin 2 => if i = 0 then 0 else d ()) :=
  Novikov.restrictSecondAxis_apply y d

@[simp] lemma extract_t_degree_zero_add (x y : (realC K).R₂) :
    extractTDegreeZero (x + y) = extractTDegreeZero x + extractTDegreeZero y := by
  change Novikov.restrictSecondAxis (x + y) =
    Novikov.restrictSecondAxis x + Novikov.restrictSecondAxis y
  exact map_add Novikov.restrictSecondAxis x y

@[simp] lemma extract_t_degree_zero_zero :
    extractTDegreeZero (0 : (realC K).R₂) = 0 := by
  change Novikov.restrictSecondAxis (0 : (realC K).R₂) = 0
  exact map_zero Novikov.restrictSecondAxis

lemma extract_t_degree_zero_sum {ι : Type*} (s : Finset ι) (f : ι → (realC K).R₂) :
    extractTDegreeZero (Finset.sum s f) =
      Finset.sum s (fun i => extractTDegreeZero (f i)) := by
  change Novikov.restrictSecondAxis (Finset.sum s f) =
    Finset.sum s (fun i => Novikov.restrictSecondAxis (f i))
  exact map_sum Novikov.restrictSecondAxis f s

@[simp] lemma extract_t_degree_zero_π₂ (a : RealNovikovSeries K) :
    extractTDegreeZero ((realC K).π₂ a) = a := by
  change Novikov.restrictSecondAxis
    (substitute (fun _ : Unit => (1 : Fin 2)) a) = a
  exact Novikov.restrictSecondAxis_substitute a

/-- Extraction at first exponent `0` is linear for multiplication by a `π₂`-pulled
one-variable series. -/
lemma extract_t_degree_zero_π₂_mul (a : RealNovikovSeries K) (y : (realC K).R₂) :
    extractTDegreeZero ((realC K).π₂ a * y) = a * extractTDegreeZero y := by
  apply NovikovSeries.ext
  intro d
  rw [extract_t_degree_zero_apply]
  let sl : Fin 2 → ↥(⊤ : AddSubgroup ℝ) := fun i => if i = 0 then 0 else d ()
  let emb : (Unit → ↥(⊤ : AddSubgroup ℝ)) → (Fin 2 → ↥(⊤ : AddSubgroup ℝ)) :=
    fun v i => if i = 0 then 0 else v ()
  change (((realC K).π₂ a * y).val sl) = (a * extractTDegreeZero y).val d
  have hmul : Novikov.novikovMulFun ((realC K).π₂ a) y sl =
      Novikov.novikovMulFun a (extractTDegreeZero y) d := by
    unfold Novikov.novikovMulFun
    let S2 : Finset (((Fin 2 → ↥(⊤ : AddSubgroup ℝ)) × (Fin 2 → ↥(⊤ : AddSubgroup ℝ)))) :=
      (finite_pair_sum_eq (T1 := fnSupport ((realC K).π₂ a).val) (T2 := fnSupport y.val)
        ((realC K).π₂ a).prop y.prop sl).toFinset
    let S1 : Finset (((Unit → ↥(⊤ : AddSubgroup ℝ)) × (Unit → ↥(⊤ : AddSubgroup ℝ)))) :=
      (finite_pair_sum_eq (T1 := fnSupport a.val) (T2 := fnSupport (extractTDegreeZero y).val)
        a.prop (extractTDegreeZero y).prop d).toFinset
    change Finset.sum S2 (fun p => ((realC K).π₂ a).val p.1 * y.val p.2) =
      Finset.sum S1 (fun q => a.val q.1 * (extractTDegreeZero y).val q.2)
    -- `π₂ a` is supported on first exponent `0`, and `sl` has first exponent `0`,
    -- so both factors of every contributing pair vanish in their first coordinate.
    have hzero : ∀ p ∈ S2, p.1 0 = 0 ∧ p.2 0 = 0 := by
      intro p hp
      simp only [S2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
      obtain ⟨hsum, hp1, _⟩ := hp
      have h10 : p.1 0 = 0 := by
        erw [novikovCosimplicialRing_π₂_apply (⊤ : AddSubgroup ℝ) a] at hp1
        by_contra hne; simp [hne] at hp1
      refine ⟨h10, ?_⟩
      have h0 := congrFun hsum 0
      simp only [Fin.isValue, Pi.add_apply, h10, zero_add, ↓reduceIte, sl] at h0
      exact h0
    have hp2emb : ∀ p ∈ S2, p.2 = emb (fun _ => p.2 1) := by
      intro p hp
      obtain ⟨_, h20⟩ := hzero p hp
      funext i; fin_cases i <;> simp [emb, h20]
    refine Finset.sum_bij (fun p _ => (fun _ : Unit => p.1 1, fun _ : Unit => p.2 1))
      ?hmem ?hinj ?hsurj ?hval
    · intro p hp
      obtain ⟨hp10, _⟩ := hzero p hp
      have hp2e := hp2emb p hp
      simp only [S2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
      obtain ⟨hsum, hp1, hp2⟩ := hp
      simp only [S1, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_⟩
      · ext u
        fin_cases u
        have h1 := congrFun hsum 1
        simp [sl] at h1
        simpa using congrArg Subtype.val h1
      · erw [novikovCosimplicialRing_π₂_apply (⊤ : AddSubgroup ℝ) a] at hp1
        simpa [hp10] using hp1
      · rw [extract_t_degree_zero_apply]
        change y.val (emb (fun _ : Unit => p.2 1)) ≠ 0
        rw [← hp2e]
        exact hp2
    · intro p1 hp1mem p2 hp2mem hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨hq1, hq2⟩ := hq
      obtain ⟨h110, h120⟩ := hzero p1 hp1mem
      obtain ⟨h210, h220⟩ := hzero p2 hp2mem
      ext i <;> fin_cases i
      · simpa using congrArg Subtype.val (h110.trans h210.symm)
      · simpa using congrArg Subtype.val (congrFun hq1 ())
      · simpa using congrArg Subtype.val (h120.trans h220.symm)
      · simpa using congrArg Subtype.val (congrFun hq2 ())
    · intro q hq
      refine ⟨(emb q.1, emb q.2), ?_, ?_⟩
      · simp only [S2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        simp only [S1, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
        obtain ⟨hsum, hq1, hq2⟩ := hq
        refine ⟨?_, ?_, ?_⟩
        · ext i
          fin_cases i <;> simp [sl, emb]
          have h := congrFun hsum ()
          simpa using congrArg Subtype.val h
        · erw [novikovCosimplicialRing_π₂_apply (⊤ : AddSubgroup ℝ) a]
          simp [emb, hq1]
        · show y.val (emb q.2) ≠ 0
          simpa [emb] using hq2
      · simp [emb]
    · intro p hp
      obtain ⟨hp10, _⟩ := hzero p hp
      erw [novikovCosimplicialRing_π₂_apply (⊤ : AddSubgroup ℝ) a]
      simp only [Fin.isValue, hp10, ↓reduceIte, extract_t_degree_zero_apply, mul_eq_mul_left_iff]
      rw [show y.val p.2 = (extractTDegreeZero y).val (fun _ : Unit => p.2 1) from by
        rw [extract_t_degree_zero_apply]
        exact congrArg y.val (hp2emb p hp)]
      left
      rw [extract_t_degree_zero_apply]
  exact (Novikov.novikovMul_val ((realC K).π₂ a) y sl).trans
    (hmul.trans (Novikov.novikovMul_val a (extractTDegreeZero y) d).symm)

/-- Extraction commutes with the second-coordinate Frobenius. -/
lemma extract_t_degree_zero_F2 (y : (realC K).R₂) :
    extractTDegreeZero (F2 (Λ := Λ) K y) =
      frobeniusRingHom (Λ := Λ) (A := K) (extractTDegreeZero y) := by
  ext d
  rw [extract_t_degree_zero_apply]
  change (F2 (Λ := Λ) K y).val (fun i : Fin 2 => if i = 0 then 0 else d ()) =
    (frobeniusRingHom (Λ := Λ) (A := K) (extractTDegreeZero y)).val d
  change (F2 (Λ := Λ) K y).val (fun i : Fin 2 => if i = 0 then 0 else d ()) =
    (frobenius (Λ := Λ) (extractTDegreeZero y)).val d
  rw [frobenius_apply_val, extract_t_degree_zero_apply]
  change y.val (scaleCoordinate (Λ := Λ) (1 : Fin 2) (fun i : Fin 2 => if i = 0 then 0 else d ())) =
    y.val (fun i : Fin 2 => if i = 0 then 0 else ⟨(d () : ℝ) / Λ, AddSubgroup.mem_top _⟩)
  apply congrArg y.val
  funext i
  fin_cases i <;> simp [scaleCoordinate]

/-- Extracting first-coordinate degree `0` from a finite matrix equation over
`R₂` yields the corresponding one-variable Frobenius matrix equation. -/
lemma extract_t_degree_zero_matrix_eq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C : Fin n → RealNovikovSeries K)
    (z : Fin n → (realC K).R₂)
    (h : ∀ i, z i = (∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (z j)) +
      (realC K).π₂ (C i)) :
    let Z : Fin n → RealNovikovSeries K := fun j => extractTDegreeZero (z j)
    ∀ i, Z i = (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) + C i := by
  intro Z i
  dsimp [Z]
  calc
    extractTDegreeZero (z i)
        = extractTDegreeZero ((∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (z j)) +
            (realC K).π₂ (C i)) := by rw [h i]
    _ = (∑ j, extractTDegreeZero ((realC K).π₂ (A i j) * F2 (Λ := Λ) K (z j))) +
        extractTDegreeZero ((realC K).π₂ (C i)) := by
      rw [extract_t_degree_zero_add, extract_t_degree_zero_sum]
    _ = (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (extractTDegreeZero (z j))) +
        C i := by
      rw [extract_t_degree_zero_π₂]
      apply congrArg (fun s => s + C i)
      apply Finset.sum_congr rfl
      intro j hj
      rw [extract_t_degree_zero_π₂_mul, extract_t_degree_zero_F2]

/-- Generalized normalized-extension extraction.  If a nonzero last coordinate
is `F₂`-fixed and the upper block satisfies `x = A F₂(x) + C F₂(xᵢ)`, then
dividing by the last coordinate and extracting first-degree zero produces a
one-variable solution of `Z = A F(Z) + C`. -/
lemma generalized_extension_extract {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C : Fin n → RealNovikovSeries K)
    (xi : (realC K).R₂) (xj : Fin n → (realC K).R₂)
    (hxi_ne : xi ≠ 0) (hxi : F2 (Λ := Λ) K xi = xi)
    (hxj : ∀ i, xj i = (∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (xj j)) +
      (realC K).π₂ (C i) * F2 (Λ := Λ) K xi) :
    ∃ Z : Fin n → RealNovikovSeries K,
      ∀ i, Z i = (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) + C i := by
  obtain ⟨u, hu⟩ := F2_fixed_nonzero_isUnit (Λ := Λ) xi hxi_ne hxi
  have hFu : F2 (Λ := Λ) K (u : (realC K).R₂) = (u : (realC K).R₂) := by
    simpa [hu] using hxi
  have hFinv : F2 (Λ := Λ) K (↑(u⁻¹) : (realC K).R₂) = (↑(u⁻¹) : (realC K).R₂) := by
    let f := (F2 (Λ := Λ) K).toMonoidWithZeroHom.toMonoidHom
    have hmapu : Units.map f u = u := Units.ext (by simpa [f] using hFu)
    simpa [f] using congrArg
      (fun w : (realC K).R₂ˣ => ((w⁻¹ : (realC K).R₂ˣ) : (realC K).R₂)) hmapu
  let z : Fin n → (realC K).R₂ := fun i => xj i * (↑(u⁻¹) : (realC K).R₂)
  have hz : ∀ i, z i = (∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (z j)) +
      (realC K).π₂ (C i) := by
    intro i
    dsimp [z]
    calc
      xj i * (↑(u⁻¹) : (realC K).R₂)
          = ((∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (xj j)) +
              (realC K).π₂ (C i) * F2 (Λ := Λ) K xi) * (↑(u⁻¹) : (realC K).R₂) := by
            rw [hxj i]
      _ = (∑ j, (realC K).π₂ (A i j) * (F2 (Λ := Λ) K (xj j) * (↑(u⁻¹) : (realC K).R₂))) +
            (realC K).π₂ (C i) := by
            rw [add_mul, Finset.sum_mul, ← hu, hFu]
            simp [mul_assoc]
      _ = (∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (xj j * (↑(u⁻¹) : (realC K).R₂))) +
            (realC K).π₂ (C i) := by
            refine congrArg (fun s => s + (realC K).π₂ (C i)) ?_
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [map_mul, hFinv]
  exact ⟨fun j => extractTDegreeZero (z j),
    extract_t_degree_zero_matrix_eq (Λ := Λ) A C z hz⟩

/-- The shear `(v, r) ↦ (v + Z r, r)` used to split a rank-one extension block. -/
noncomputable def blockShear {n : ℕ} (Z : Fin n → RealNovikovSeries K) :
    ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) ≃ₗ[RealNovikovSeries K]
      ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) where
  toFun p := (fun i => p.1 i + Z i * p.2, p.2)
  invFun p := (fun i => p.1 i - Z i * p.2, p.2)
  left_inv p := by
    ext i <;> simp
  right_inv p := by
    ext i <;> simp
  map_add' p q := by
    apply Prod.ext
    · funext i
      change p.1 i + q.1 i + Z i * (p.2 + q.2) =
        (p.1 i + Z i * p.2) + (q.1 i + Z i * q.2)
      ring
    · rfl
  map_smul' r p := by
    apply Prod.ext
    · funext i
      change r * p.1 i + Z i * (r * p.2) = r * (p.1 i + Z i * p.2)
      ring
    · rfl

/-- The block Frobenius with arbitrary upper-left matrix `A` and extension
column `C`. -/
noncomputable def blockFrobeniusGeneral {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K)) (C : Fin n → RealNovikovSeries K) :
    ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) →
      ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) :=
  fun p => (A *ᵥ (fun i => frobeniusRingHom (Λ := Λ) (A := K) (p.1 i)) +
      fun i => C i * frobeniusRingHom (Λ := Λ) (A := K) p.2,
    frobeniusRingHom (Λ := Λ) (A := K) p.2)

/-- A shear by a solution of `Z = A F(Z) + C` kills the extension column of the
block Frobenius with upper-left block `A`. -/
lemma blockShear_conjugates_general {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C Z : Fin n → RealNovikovSeries K)
    (hZ : ∀ i, Z i = (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) + C i)
    (p : (Fin n → RealNovikovSeries K) × RealNovikovSeries K) :
    (blockShear Z).symm (blockFrobeniusGeneral (Λ := Λ) A C ((blockShear Z) p)) =
      (A *ᵥ (fun i => frobeniusRingHom (Λ := Λ) (A := K) (p.1 i)),
        frobeniusRingHom (Λ := Λ) (A := K) p.2) := by
  apply Prod.ext
  · funext i
    simp only [blockShear, LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk,
      blockFrobeniusGeneral, LinearEquiv.coe_mk, map_add, map_mul, Pi.add_apply, Matrix.mulVec,
      dotProduct]
    rw [hZ i]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring_nf
  · simp [blockFrobeniusGeneral, blockShear]

/-- Coordinates for the constant isocrystal attached to the free `K`-module
`Fin n → K`. -/
noncomputable def constPiLinearEquiv (n : ℕ) :
    ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
      ({ M := Fin n → K } : FiniteProjectiveModule K)).M ≃ₗ[RealNovikovSeries K]
      (Fin n → RealNovikovSeries K) :=
  (Novikov.novikovBaseChangeEquivPi (Γ := (⊤ : AddSubgroup ℝ)) (A := K)
      (ι := Unit) (ι' := Fin n)).trans
    (Novikov.novikovPiEquiv (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := K) (M := K))

/-- On pure tensors, `constPiLinearEquiv` is the expected coordinate map. -/
lemma constPiLinearEquiv_tmul_apply (n : ℕ) (r : RealNovikovSeries K) (v : Fin n → K)
    (i : Fin n) (d : Unit → ↥(⊤ : AddSubgroup ℝ)) :
    (constPiLinearEquiv (Λ := Λ) (K := K) n (r ⊗ₜ[K] v) i) d = v i * r d := by
  change ((Novikov.novikovPiEquiv (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := K) (M := K))
    ((Novikov.novikovBaseChangeEquivPi (Γ := (⊤ : AddSubgroup ℝ)) (A := K)
      (ι := Unit) (ι' := Fin n))
      (r ⊗ₜ[K] v)) i) d = v i * r d
  have hbc := LinearMap.congr_fun
    (Novikov.novikovBaseChangeMap_eq_equivPi (Γ := (⊤ : AddSubgroup ℝ)) (A := K)
      (ι := Unit) (ι' := Fin n)).symm (r ⊗ₜ[K] v)
  have h1 : ((Novikov.novikovPiEquiv (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := K) (M := K))
      ((Novikov.novikovBaseChangeEquivPi (Γ := (⊤ : AddSubgroup ℝ)) (A := K)
        (ι := Unit) (ι' := Fin n))
        (r ⊗ₜ[K] v)) i) =
      ((Novikov.novikovPiEquiv (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := K) (M := K))
      ((Novikov.novikovBaseChangeMap (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit)
        (A := K) (M := Fin n → K))
        (r ⊗ₜ[K] v)) i) := by
    exact congrFun (congrArg (fun s =>
      (Novikov.novikovPiEquiv (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := K) (M := K)) s) hbc) i
  rw [h1]
  rw [Novikov.novikovBaseChangeMap_tmul]
  change (Novikov.novikovSeriesMul r
      (Novikov.novikovMonomial v (0 : Unit → ↥(⊤ : AddSubgroup ℝ))) Novikov.smulAddHom d) i =
      v i * r d
  have hright := Novikov.novikovSeriesMul_right_monomial r v Novikov.smulAddHom
    (0 : Unit → ↥(⊤ : AddSubgroup ℝ)) d
  simp only [add_zero] at hright
  have hi := congrFun hright i
  simpa [Novikov.smulAddHom, mul_comm] using hi

/-- `constPiLinearEquiv` identifies the Frobenius on the constant free
isocrystal with coordinatewise one-variable Frobenius. -/
lemma constPiLinearEquiv_commute_frobenius (n : ℕ)
    (x : ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
      ({ M := Fin n → K } : FiniteProjectiveModule K)).M) :
    constPiLinearEquiv (Λ := Λ) (K := K) n
      (((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
        ({ M := Fin n → K } : FiniteProjectiveModule K)).frobeniusEquiv x) =
      fun i => frobeniusRingHom (Λ := Λ) (A := K)
        ((constPiLinearEquiv (Λ := Λ) (K := K) n x) i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [show (((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
        ({ M := Fin n → K } : FiniteProjectiveModule K)).frobeniusEquiv (x + y)) =
        (((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
          ({ M := Fin n → K } : FiniteProjectiveModule K)).frobeniusEquiv x) +
        (((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
          ({ M := Fin n → K } : FiniteProjectiveModule K)).frobeniusEquiv y) by
          exact map_add (((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
            ({ M := Fin n → K } : FiniteProjectiveModule K)).frobeniusEquiv) x y]
      rw [(constPiLinearEquiv (Λ := Λ) (K := K) n).map_add]
      rw [hx, hy]
      funext i
      change frobeniusRingHom (Λ := Λ) (A := K) ((constPiLinearEquiv (Λ := Λ) (K := K) n x) i) +
          frobeniusRingHom (Λ := Λ) (A := K) ((constPiLinearEquiv (Λ := Λ) (K := K) n y) i) =
        frobeniusRingHom (Λ := Λ) (A := K) ((constPiLinearEquiv (Λ := Λ) (K := K) n (x + y)) i)
      rw [show (constPiLinearEquiv (Λ := Λ) (K := K) n (x + y)) i =
          (constPiLinearEquiv (Λ := Λ) (K := K) n x) i +
            (constPiLinearEquiv (Λ := Λ) (K := K) n y) i by
        exact congrFun ((constPiLinearEquiv (Λ := Λ) (K := K) n).map_add x y) i]
      rw [map_add]
  | tmul r v =>
      change constPiLinearEquiv (Λ := Λ) (K := K) n
          (frobeniusRingHom (Λ := Λ) (A := K) r ⊗ₜ[K] v) =
        fun i => frobeniusRingHom (Λ := Λ) (A := K)
          ((constPiLinearEquiv (Λ := Λ) (K := K) n (r ⊗ₜ[K] v)) i)
      ext i d
      rw [constPiLinearEquiv_tmul_apply (Λ := Λ) n]
      change v i * (frobeniusRingHom (Λ := Λ) (A := K) r) d =
        (frobeniusRingHom (Λ := Λ) (A := K)
          ((constPiLinearEquiv (Λ := Λ) (K := K) n (r ⊗ₜ[K] v)) i)) d
      simp only [frobeniusRingHom, coordinateFrobeniusRingHom_apply]
      rw [constPiLinearEquiv_tmul_apply (Λ := Λ) n r v i (scaleCoordinate (Λ := Λ) () d)]

/-- The standard linear equivalence between an `n`-block plus one last coordinate
and functions on `Fin (n+1)`, implemented using `Fin.snoc`. -/
noncomputable def finSnocLinearEquiv (n : ℕ) :
    ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) ≃ₗ[RealNovikovSeries K]
      (Fin (n+1) → RealNovikovSeries K) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last n))
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
  map_add' p q := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
  map_smul' r p := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp

/-- `finSnocLinearEquiv` commutes with coordinatewise Frobenius. -/
lemma finSnocLinearEquiv_frobenius {n : ℕ}
    (p : (Fin n → RealNovikovSeries K) × RealNovikovSeries K) :
    finSnocLinearEquiv (K := K) n
      ((fun i => frobeniusRingHom (Λ := Λ) (A := K) (p.1 i)),
        frobeniusRingHom (Λ := Λ) (A := K) p.2) =
      fun i => frobeniusRingHom (Λ := Λ) (A := K) ((finSnocLinearEquiv (K := K) n p) i) := by
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [finSnocLinearEquiv]

/-- In `Fin.snoc` block coordinates, multiplying by a block matrix is
`blockFrobeniusGeneral`. -/
lemma finSnocLinearEquiv_blockFrobeniusGeneral {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (RealNovikovSeries K))
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C : Fin n → RealNovikovSeries K)
    (hblock : ∀ i j : Fin n, T i.castSucc j.castSucc = A i j)
    (hcol : ∀ i : Fin n, T i.castSucc (Fin.last n) = C i)
    (hlastrow : ∀ j : Fin n, T (Fin.last n) j.castSucc = 0)
    (hlastdiag : T (Fin.last n) (Fin.last n) = 1)
    (v : Fin (n + 1) → RealNovikovSeries K) :
    (finSnocLinearEquiv (K := K) n).symm
      (T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (v j))) =
    blockFrobeniusGeneral (Λ := Λ) A C ((finSnocLinearEquiv (K := K) n).symm v) := by
  apply Prod.ext
  · funext i
    change (T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (v j))) i.castSucc =
      (blockFrobeniusGeneral (Λ := Λ) A C ((finSnocLinearEquiv (K := K) n).symm v)).1 i
    rw [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp [finSnocLinearEquiv, blockFrobeniusGeneral, hblock, hcol, Matrix.mulVec, dotProduct]
  · change (T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (v j))) (Fin.last n) =
      (blockFrobeniusGeneral (Λ := Λ) A C ((finSnocLinearEquiv (K := K) n).symm v)).2
    rw [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    have hsum0 : (∑ x : Fin n,
        T (Fin.last n) x.castSucc * frobeniusRingHom (Λ := Λ) (A := K) (v x.castSucc)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp [hlastrow]
    rw [hsum0]
    simp [finSnocLinearEquiv, blockFrobeniusGeneral, hlastdiag]

/-- If coordinates conjugate the Frobenius matrix to the identity Frobenius,
package the coordinate change as an isomorphism to the constant free
isocrystal. -/
noncomputable def coordinateIsoToConst {n : ℕ} (I : NovikovIsocrystal (Λ := Λ) K)
    (e : I.M ≃ₗ[RealNovikovSeries K] (Fin n → RealNovikovSeries K))
    (T : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (B : (Fin n → RealNovikovSeries K) ≃ₗ[RealNovikovSeries K] (Fin n → RealNovikovSeries K))
    (hB : ∀ v, B (T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (v j))) =
      fun i => frobeniusRingHom (Λ := Λ) (A := K) (B v i))
    (hF : ∀ x, e (I.frobeniusEquiv x) = T *ᵥ
      (fun j => frobeniusRingHom (Λ := Λ) (A := K) (e x j))) :
    I ≅ (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj
      ({ M := Fin n → K } : FiniteProjectiveModule K) := by
  let P : FiniteProjectiveModule K := { M := Fin n → K }
  let J := (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := K)).obj P
  let Lcoord : I.M ≃ₗ[RealNovikovSeries K] (Fin n → RealNovikovSeries K) := e.trans B
  let L : I.M ≃ₗ[RealNovikovSeries K] J.M :=
    Lcoord.trans (constPiLinearEquiv (Λ := Λ) (K := K) n).symm
  have hLcoord : ∀ x, Lcoord (I.frobeniusEquiv x) =
      fun i => frobeniusRingHom (Λ := Λ) (A := K) (Lcoord x i) := by
    intro x
    dsimp [Lcoord]
    rw [hF x]
    exact hB (e x)
  have hL : ∀ x, J.frobeniusEquiv (L x) = L (I.frobeniusEquiv x) := by
    intro x
    apply (constPiLinearEquiv (Λ := Λ) (K := K) n).injective
    rw [constPiLinearEquiv_commute_frobenius (Λ := Λ) n (L x)]
    change (fun i => frobeniusRingHom (Λ := Λ) (A := K)
        ((constPiLinearEquiv (Λ := Λ) (K := K) n (L x)) i)) =
      constPiLinearEquiv (Λ := Λ) (K := K) n (L (I.frobeniusEquiv x))
    dsimp [L]
    simp only [LinearEquiv.apply_symm_apply]
    exact (hLcoord x).symm
  refine
    { hom := { toLinearMap := L.toLinearMap, commute_frobenius := hL }
      inv := { toLinearMap := L.symm.toLinearMap, commute_frobenius := ?_ }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · intro y
    apply L.injective
    calc
      L (I.frobeniusEquiv (L.symm y)) = J.frobeniusEquiv (L (L.symm y)) := (hL (L.symm y)).symm
      _ = J.frobeniusEquiv y := by rw [LinearEquiv.apply_symm_apply]
      _ = L (L.symm (J.frobeniusEquiv y)) :=
          (LinearEquiv.apply_symm_apply L (J.frobeniusEquiv y)).symm
  · apply NovikovIsocrystal.hom_ext
    ext x
    exact L.symm_apply_apply x
  · apply NovikovIsocrystal.hom_ext
    ext x
    exact L.apply_symm_apply x

end Novikov.Descent
