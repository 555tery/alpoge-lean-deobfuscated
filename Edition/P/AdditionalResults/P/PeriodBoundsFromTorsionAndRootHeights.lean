/- Reading edition
Combines a torsion coordinate bound with half-period root separation and Weierstrass
estimates to bound inverse periods, period ratios and entries of the lattice inclusion
matrix.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction
import P.AdditionalResults.W.WeierstrassUniformizationAndIsogenies
import P.AdditionalResults.R.ReducedLatticeWeierstrassEstimates
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings
import P.AdditionalResults.P.PeriodicStripSamplingEstimate
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod

def TorsionXCoordinateBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (legendreCurveAt l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖pointX2 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma det_ne_zero8 {l : ℂ} (Λ : PeriodData l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hOmegaOne2, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hOmegaOne2, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have hIndepFirst := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have hIndepSecond := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have hEntry00Zero : Λ.M 0 0 = 0 := by exact_mod_cast hIndepSecond.2
  have hEntry01Zero : Λ.M 0 1 = 0 := by have := hIndepFirst.2; simp at this; exact_mod_cast this
  have hω := first_period_ne_zero6 Λ.L1
  apply hω
  rw [Λ.hOmegaOne2, hEntry00Zero, hEntry01Zero]
  simp

lemma index_pos2 {l : ℂ} (Λ : PeriodData l) : 0 < Λ.N := Int.natAbs_pos.mpr (det_ne_zero8 Λ)

lemma cast_index_eq_abs_det {l : ℂ} (Λ : PeriodData l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [PeriodData.N, Nat.cast_natAbs, Int.cast_abs]

lemma first_period_le_index_mul {l : ℂ} (Λ : PeriodData l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.hOmegaOne2, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have hNonzero : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast det_ne_zero8 Λ) (first_period_ne_zero6 Λ.L2)
  have := (lattice_norm_lower_bound2 Λ.L1 Λ.assemble_reconstruction_input).2 _ hmem hNonzero
  rw [norm_mul, Complex.norm_intCast, ← cast_index_eq_abs_det] at this
  exact this

lemma first_period_div_not_mem_lattice (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod

lemma uniformized_legendre_nonsingular (hUniform15 : U.MatrixInvDetDerivative) {l : ℂ} (Λ : PeriodData l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (legendreCurveAt l).toAffine.Nonsingular (U.hxPowPos Λ.L1 (legendreA2Coeff l) z) (U.weierstrassY2 Λ.L1 z) := by
  have hNonzero : U.uniformizationPoint2 Λ.L1 (legendreA2Coeff l) (U.shiftedWeierstrassCurve Λ.L1 (legendreA2Coeff l)) z ≠ 0 :=
    fun h => hz (((hUniform15 Λ.L1 (legendreA2Coeff l)).2.1 z).mp h)
  rw [← U.shifted_curve_eq_legendre_curve Λ.L1 l Λ.eval_L1]
  unfold U.uniformizationPoint2 at hNonzero
  split_ifs at hNonzero with h
  · exact h.2
  · exact absurd rfl hNonzero

lemma ne_zero_and_ne_one (hUniform15 : U.MatrixInvDetDerivative) (hStep26 : U.WeierstrassPSurjectivity) {l : ℂ} (Λ : PeriodData l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, hZSpec23⟩ := hStep26 Λ.L1 (legendreA2Coeff l / 3)
    have h := uniformized_legendre_nonsingular hUniform15 Λ z hz
    have hx : U.hxPowPos Λ.L1 (legendreA2Coeff l) z = 0 := by simp [U.hxPowPos, hZSpec23]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [legendreCurveAt, legendreA2Coeff] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.weierstrassY2 Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, hZSpec23⟩ := hStep26 Λ.L1 (legendreA2Coeff l / 3 + 1)
    have h := uniformized_legendre_nonsingular hUniform15 Λ z hz
    have hx : U.hxPowPos Λ.L1 (legendreA2Coeff l) z = 1 := by simp [U.hxPowPos, hZSpec23]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [legendreCurveAt, legendreA2Coeff] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.weierstrassY2 Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod

lemma zero_nearest_to_tenth_period (L : PeriodPair) (hL : IsReduced3 L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (lattice_norm_lower_bound2 L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma inverse_first_period_sq_le (hPointInput2 : TorsionXCoordinateBound) (hUniform15 : U.MatrixInvDetDerivative) (hStep26 : U.WeierstrassPSurjectivity) {l : ℂ} (Λ : PeriodData l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨hLowerBound, hLamBound⟩ := ne_zero_and_ne_one hUniform15 hStep26 Λ
  set L := Λ.L1 with hSlopeDef2
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have hzNotMem : z ∉ L.lattice := first_period_div_not_mem_lattice L 10 (by norm_num)
  set P := U.uniformizationPoint2 L (legendreA2Coeff l) (U.shiftedWeierstrassCurve L (legendreA2Coeff l)) z with hP
  have hZeroIff := (hUniform15 L (legendreA2Coeff l)).2.1
  have hP0 : P ≠ 0 := fun h => hzNotMem ((hZeroIff z).mp h)
  have hTenSmulP : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.shiftedWeierstrassCurve L (legendreA2Coeff l)).toAffine.Point :=
      AddMonoidHom.mk' (U.uniformizationPoint2 L (legendreA2Coeff l) (U.shiftedWeierstrassCurve L (legendreA2Coeff l))) (hUniform15 L (legendreA2Coeff l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have hTenSmulZ : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [hTenSmulZ]
    exact (hZeroIff L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : pointX2 P = U.hxPowPos L (legendreA2Coeff l) z := by
    have hPNeZero := hP0
    simp only [hP, U.uniformizationPoint2] at hPNeZero ⊢
    split_ifs at hPNeZero ⊢ with h
    · rfl
    · exact absurd rfl hPNeZero
  have hTorsionPoint : ∀ (T : (U.shiftedWeierstrassCurve L (legendreA2Coeff l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖pointX2 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.shifted_curve_eq_legendre_curve L l Λ.eval_L1]; exact hPointInput2 l hLowerBound hLamBound
  have hx := hTorsionPoint P 10 (by norm_num) hTenSmulP hP0
  rw [hxP] at hx
  have hzEq : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (weierstrass_p_principal_part_bound L Λ.assemble_reconstruction_input z (by rw [hzEq]; exact div_ne_zero (first_period_ne_zero6 L) (by norm_num))
    (by rw [hzEq]; exact zero_nearest_to_tenth_period L Λ.assemble_reconstruction_input)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [first_period_ne_zero6 L]
    rw [hzEq, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have hOmegaPos6 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [hzEq, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.hxPowPos L (legendreA2Coeff l) z + legendreA2Coeff l / 3 := by
    simp [U.hxPowPos]
  have hAlphaDivBound : ‖legendreA2Coeff l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, legendreA2Coeff, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have degree_blockSum_ge : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have hWeierstrassNorm : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.hxPowPos L (legendreA2Coeff l) z‖ + ‖legendreA2Coeff l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at degree_blockSum_ge
  have hqNonneg : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

theorem ReducedPeriodEstimates.basic_period_bounds_of_uniformization (hPointInput2 : TorsionXCoordinateBound) (hUniform15 : U.MatrixInvDetDerivative) (hStep26 : U.WeierstrassPSurjectivity) : CyclicIsogenyBounds.PeriodMethod.A.FirstPeriodComparisonBounds := fun _ Λ =>
  ⟨inverse_first_period_sq_le hPointInput2 hUniform15 hStep26 Λ, first_period_le_index_mul Λ⟩

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod NumberField

lemma max_one_le_exp_pos_log (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma max_one_norm_le_exp_log_height {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (max_one_le_exp_pos_log _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have hWitness : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← hWitness]
  linarith

lemma le_exp_of_sq_le_exp_twice (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

theorem ReducedPeriodEstimates.inverse_period_exp_of_uniformization (hPointInput2 : TorsionXCoordinateBound) (hUniform15 : U.MatrixInvDetDerivative) (hStep26 : U.WeierstrassPSurjectivity) : CyclicIsogenyBounds.PeriodMethod.A.InverseFirstPeriodBounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, hEllLarge⟩ := H
  have hFinrankPos7 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hasDerivAt_weighted_term : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast index_pos2 Λ
  have hLogNonneg59 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hLogEq11 : projective_height_properties l1 Λ.N = 3 * affineHeight2 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hEllLarge
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (max_one_norm_le_exp_log_height ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ affineHeight2 l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have hNLeExp : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have hLogBound : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ affineHeight2 l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr hLogBound
  have hA := inverse_first_period_sq_le hPointInput2 hUniform15 hStep26 Λ
  have hOmegaPos6 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 Λ.L1)
  have hOmegaTwoPos : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have hInvNormSqBound : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := first_period_le_index_mul Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hOmegaTwoPos, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hOmegaPos6]
    linarith
  refine ⟨le_exp_of_sq_le_exp_twice _ _ (by positivity) ?_, le_exp_of_sq_le_exp_twice _ _ (by positivity) ?_⟩
  · refine hInvNormSqBound.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hNLeExp 2
    refine hs.trans ((mul_le_mul hN2 hInvNormSqBound (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod NumberField

lemma exists_nearest_lattice_point (L : PeriodPair) (z : ℂ) :
    ∃ w0 ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - w0‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma weierstrass_p_bound_away_from_lattice (L : PeriodPair) (hL : IsReduced3 L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨w0, hw0, hMinimal⟩ := exists_nearest_lattice_point L z
  have hOmegaPos6 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 L)
  set z' := z - w0
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨w0, hw0⟩).symm
  have hOmegaLeZ : ‖L.ω₁‖ ≤ ‖z'‖ := hR w0 hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hOmegaPos6 hOmegaLeZ)
  have hzMinimal : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := hMinimal (w0 + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (w0 + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := weierstrass_p_principal_part_bound L hL z' hz' hzMinimal
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hOmegaPos6 hOmegaLeZ) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have degree_blockSum_ge : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have hScaledInvSq : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma half_le_abs_half_sub_int (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma half_period_strip_lattice_distance (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := first_period_ne_zero6 L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have hImEq : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hImEq]
  have h1 := half_le_abs_half_sub_int n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod NumberField

lemma half_period_difference_sinh_bound (L : PeriodPair) (hL : IsReduced3 L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have hOmegaPos6 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 L)
  have hy0 : 0 ≤ y := by linarith
  have hDistBound : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (half_period_strip_lattice_distance L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := hDistBound t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have hWeierstrassBound : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => weierstrass_p_bound_away_from_lattice L hL _ (hDistBound t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := hWeierstrassBound t ht
    have h2 := hWeierstrassBound 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have hValuesZero : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have hMaxBound := CyclicIsogenyBounds.PeriodMethod.periodic_strip_sampling_bound φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) hValuesZero (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at hMaxBound
  rw [le_div_iff₀ hs] at hMaxBound
  exact hMaxBound

lemma half_period_cubic_root (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (ad_cube_zero_real_cast L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [ad_cube_zero_real_cast, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma eq_root_of_eval_prod_eq_zero (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma half_period_diff_eq_distinct_root_diff (L : PeriodPair) (c : ℂ) (hDrop2 : U.WeierstrassPairInjectiveModLattice2) (ρ : Fin 3 → ℂ)
    (hRoots12 : ad_cube_zero_real_cast L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have hHalfOmegaTwoMem : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have hHalfSumMem : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := half_period_cubic_root L c _ hHalfOmegaTwoMem hn2
  obtain ⟨d3, hD3Spec⟩ := half_period_cubic_root L c _ hHalfSumMem hn3
  rw [hRoots12] at r2 hD3Spec
  obtain ⟨i, hi⟩ := eq_root_of_eval_prod_eq_zero ρ _ r2
  obtain ⟨j, hj⟩ := eq_root_of_eval_prod_eq_zero ρ _ hD3Spec
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := hDrop2 L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma exp_neg_log_height_le_norm {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := max_one_norm_le_exp_log_height ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma hundred_le_lam (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have hExpCompare : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have hMulBound : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have hMulLe := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod NumberField

lemma norm_period_ratio_le (L : PeriodPair) (hL : IsReduced3 L) (hDrop2 : U.WeierstrassPairInjectiveModLattice2) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (hRoots12 : ad_cube_zero_real_cast L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, hReBound, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hReSq : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp hReBound).1 (abs_le.mp hReBound).2
    linarith
  have hSqLt : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have hyLower : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have hyGeFour : 4 ≤ y := by linarith
  have hS := half_period_difference_sinh_bound L ⟨hy0, hReBound, hT⟩ hyGeFour
  obtain ⟨i, j, hd, hNonzero⟩ := half_period_diff_eq_distinct_root_diff L c hDrop2 (fun k => ι (R k)) hRoots12
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply hNonzero; rw [sub_eq_zero.mp h]
  have hMapSub : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have hEmbedBound := exp_neg_log_height_le_norm ι _ hδ
  have hHeightBound : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have hSepLower : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [hMapSub]; exact (Real.exp_le_exp.mpr (by linarith)).trans hEmbedBound
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hOmegaInvSq : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right hSepLower hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := hundred_le_lam y ℓ hℓ hyLower
  linarith

lemma root_data_coord_height_le {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (coefficientVector4 l1 r k) ≤ Height.logHeight (coefficientVector4 l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (coefficientVector4 l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma logHeight_coord_le {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (coefficientVector4 l1 r) := by
  fin_cases i
  · exact root_data_coord_height_le l1 r 6
  · exact root_data_coord_height_le l1 r 7
  · exact root_data_coord_height_le l1 r 8

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates NumberField

theorem ReducedPeriodEstimates.period_ratios_of_uniformization (hPointInput2 : TorsionXCoordinateBound) (hUniform15 : U.MatrixInvDetDerivative) (hStep26 : U.WeierstrassPSurjectivity) (hDrop2 : U.WeierstrassPairInjectiveModLattice2) : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := ReducedPeriodEstimates.inverse_period_exp_of_uniformization hPointInput2 hUniform15 hStep26 l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, hEllLarge⟩ := H
  have hFinrankPos7 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ affineHeight2 l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast index_pos2 Λ
  have hLogNonneg59 : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLogEq11 : projective_height_properties l1 Λ.N = 3 * affineHeight2 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hEllLarge
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hasDerivAt_weighted_term : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N := by
      rw [hLogEq11]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right hFinrankPos7.le hLogTwoLeOne
    nlinarith
  constructor
  ·
    refine norm_period_ratio_le Λ.L1 Λ.assemble_reconstruction_input hDrop2 (legendreA2Coeff l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.eval_L1]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * affineHeight2 l1 ≤ (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N / 3 := by
        rw [hLogEq11]; nlinarith
      nlinarith
  ·
    have hPolyFactor : ad_cube_zero_real_cast Λ.L2 (legendreA2Coeff l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [PeriodData.toPoint2, PeriodData.matrixBlock]
    refine norm_period_ratio_le Λ.L2 Λ.latticeRelation hDrop2 (legendreA2Coeff l) ι r (Height.logHeight (coefficientVector4 l1 r)) ℓ (logHeight_coord_le l1 r) hPolyFactor
      hℓ he.2 ?_
    have hWitness : Height.logHeight (coefficientVector4 l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N := by
      rw [div_le_iff₀ hFinrankPos7] at hh; linarith
    nlinarith

theorem ReducedPeriodEstimates.matrix_entries_of_period_ratios (hf : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds) : CyclicIsogenyBounds.PeriodMethod.A.PeriodMatrixEntryBound := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hEllLarge
  have hN := first_period_le_index_mul Λ
  have hNNonneg : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have hOmegaTwoPos : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 Λ.L2)
  have hOmegaPos6 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero6 Λ.L1)
  have hA := (lattice_norm_lower_bound2 Λ.L2 Λ.latticeRelation).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have hOmegaTwoBound : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [first_period_ne_zero6 Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (Control : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ Control * ‖Λ.L2.ω₁‖ →
      Control ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b Control h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ Control :=
      le_of_mul_le_mul_right h1 hOmegaTwoPos
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have hRowBound := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.hOmegaOne2]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact hRowBound.1
  · exact hRowBound.2
  · exact r1.1
  · exact r1.2

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

theorem basic_period_bounds_of_torsion (hPointInput2 : TorsionXCoordinateBound) : CyclicIsogenyBounds.PeriodMethod.A.FirstPeriodComparisonBounds := basic_period_bounds_of_uniformization hPointInput2 uniformization_group_properties weierstrass_p_surjective_off_lattice

theorem inverse_period_exp_of_torsion (hPointInput2 : TorsionXCoordinateBound) : CyclicIsogenyBounds.PeriodMethod.A.InverseFirstPeriodBounds := inverse_period_exp_of_uniformization hPointInput2 uniformization_group_properties weierstrass_p_surjective_off_lattice

theorem period_ratio_bounds_of_torsion (hPointInput2 : TorsionXCoordinateBound) : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds := period_ratios_of_uniformization hPointInput2 uniformization_group_properties weierstrass_p_surjective_off_lattice weierstrass_pair_injective_mod_lattice

theorem matrix_entry_bounds_of_torsion (hPointInput2 : TorsionXCoordinateBound) : CyclicIsogenyBounds.PeriodMethod.A.PeriodMatrixEntryBound := matrix_entries_of_period_ratios (period_ratio_bounds_of_torsion hPointInput2)

end CyclicIsogenyBounds.PeriodMethod
