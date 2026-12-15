/- Reading edition
Studies the infimum over determinant-one complex matrices of products of norm powers of
their rows. The constant is positive and finite, scales under scalars and conjugation, and
bounds log |det γ| for row-bounded matrices.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions
import P.SurfaceInequalities.D.DeterminantBoundsAndScaledNorms

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open scoped ENNReal NNReal

namespace minProd_properties
variable {n m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞}

lemma minProd_eq_iInf : unimodularMinimum m N = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, scale2 m N (γ k) := rfl

lemma minProd_pos (hm : 0 < m) (hN : IsHomogeneousGauge m N) : 0 < unimodularMinimum m N := by
  obtain ⟨κ, hκ, hle⟩ := exists_pos_mul_enorm_le_of_homogeneous (scale2 m N) (continuous_scaled_norm m hN.continuous)
    (fun c hc => ENNReal.rpow_pos (hN.pos c hc) (hN.finite c).ne) (tensor_pow_smul2 m hm N hN.smul)
  have key : κ ^ n / n.factorial ≤ unimodularMinimum m N := by
    rw [minProd_eq_iInf]
    refine le_iInf₂ fun γ hγ => ?_
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ℝ≥0∞) ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
      have := enorm_det_le_factorial_mul_prod (n := n) γ
      have e : (Matrix.of γ).det = 1 := hγ
      rw [e] at this; simpa using this
    calc κ ^ n = κ ^ n * 1 := (mul_one _).symm
      _ ≤ κ ^ n * (n.factorial * ∏ k, ‖γ k‖ₑ) := by gcongr
      _ = (∏ k, κ * ‖γ k‖ₑ) * n.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (∏ k, scale2 m N (γ k)) * n.factorial := by
          gcongr with k
          exact hle _
  exact lt_of_lt_of_le (ENNReal.div_pos (pow_ne_zero _ hκ.ne') (ENNReal.natCast_ne_top _)) key

lemma minProd_lt_top (hN : IsHomogeneousGauge m N) : unimodularMinimum m N < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.det_one) ?_
  exact ENNReal.prod_lt_top fun k _ =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne

lemma minProd_mul_det_le_prod (hm : 0 < m) (hHomog23 : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c)
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0) :
    unimodularMinimum m N * ‖γ.det‖ₑ ≤ ∏ k, scale2 m N (γ k) := by
  obtain _ | n := n
  · have h1 : unimodularMinimum m N = 1 := by
      rw [minProd_eq_iInf]
      apply le_antisymm
      · exact (iInf₂_le (1 : Matrix (Fin 0) (Fin 0) ℂ) (by simp)).trans (by simp)
      · exact le_iInf₂ fun _ _ => by simp
    simp [h1]
  · let γ' := γ.updateRow 0 (γ.det⁻¹ • γ 0)
    have hDetAux4 : γ'.det = 1 := by
      simp only [γ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hγ]
    have h1 : unimodularMinimum m N ≤ ∏ j, scale2 m N (γ' j) := iInf₂_le γ' hDetAux4
    have h2 : ∏ j, scale2 m N (γ' j) = ‖γ.det⁻¹‖ₑ * ∏ j, scale2 m N (γ j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => scale2 m N (γ j))]
      have e0 : γ' 0 = γ.det⁻¹ • γ 0 := Matrix.updateRow_self
      have hNegS : ∀ j : Fin n, γ' j.succ = γ j.succ := fun j => Matrix.updateRow_ne (Fin.succ_ne_zero j)
      simp only [e0, hNegS, tensor_pow_smul2 m hm N hHomog23, mul_assoc]
    calc unimodularMinimum m N * ‖γ.det‖ₑ ≤ (‖γ.det⁻¹‖ₑ * ∏ j, scale2 m N (γ j)) * ‖γ.det‖ₑ := by
          gcongr; rw [← h2]; exact h1
      _ = ∏ j, scale2 m N (γ j) := by
          rw [mul_comm, ← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hγ, enorm_one, one_mul]

lemma minProd_smul_scale (a : ℝ≥0) (ha : 0 < a) :
    unimodularMinimum m (fun c => (a : ℝ≥0∞) * N c) = (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * unimodularMinimum m N := by
  have hProdBound : ∀ γ : Matrix (Fin n) (Fin n) ℂ, ∏ k, ((a : ℝ≥0∞) * N (γ k)) ^ (m / 2 : ℝ) =
      (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * ∏ k, N (γ k) ^ (m / 2 : ℝ) := by
    intro γ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m / 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2; ring
  have h0 : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using ha) ENNReal.coe_ne_top).ne'
  have ht : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold unimodularMinimum
  simp_rw [hProdBound, ENNReal.mul_iInf_of_ne h0 ht]

lemma minProd_le_conj (N' : (Fin n → ℂ) → ℝ≥0∞) : unimodularMinimum m N' ≤ unimodularMinimum m (fun c => N' (star c)) := by
  refine le_iInf₂ fun γ hγ => ?_
  refine (iInf₂_le (γ.map star) ?_).trans (le_of_eq ?_)
  · have h := RingHom.map_det (starRingEnd ℂ) γ
    rw [hγ, map_one] at h
    exact h.symm
  · rfl

lemma minProd_conj_eq : unimodularMinimum m (fun c => N (star c)) = unimodularMinimum m N := by
  apply le_antisymm
  · have h := minProd_le_conj (m := m) (fun c => N (star c))
    simp only [star_star] at h
    exact h
  · exact minProd_le_conj N

lemma log_det_le_neg_log_minProd (hm : 0 < m) (hN : IsHomogeneousGauge m N) (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0)
    (h1 : ∀ k, N (γ k) ≤ 1) : Real.log ‖γ.det‖ ≤ -Real.log (unimodularMinimum m N).toReal := by
  have hI0 := minProd_pos hm hN
  have hLimitAux := minProd_lt_top hN
  have h := (minProd_mul_det_le_prod hm hN.smul γ hγ).trans
    (Finset.prod_le_one fun k _ => scaled_norm_le_one (h1 k))
  have hr : (unimodularMinimum m N).toReal * ‖γ.det‖ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_one] at this
  have hIntegralRealBound : 0 < (unimodularMinimum m N).toReal := ENNReal.toReal_pos hI0.ne' hLimitAux.ne
  have hd : 0 < ‖γ.det‖ := norm_pos_iff.2 hγ
  have := Real.log_nonpos (by positivity) hr
  rw [Real.log_mul hIntegralRealBound.ne' hd.ne'] at this
  linarith

lemma exists_rows_lt_one_det_gt_exp (hm : 0 < m) (hN : IsHomogeneousGauge m N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → Fin n → ℂ, (∀ k, N (x k) < 1) ∧
      Real.exp (-Real.log (unimodularMinimum m N).toReal - ε) < ‖(Matrix.of x).det‖ := by
  have hI0 := minProd_pos hm hN
  have hLimitAux := minProd_lt_top hN
  have hIntegralRealBound : 0 < (unimodularMinimum m N).toReal := ENNReal.toReal_pos hI0.ne' hLimitAux.ne
  have hc1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hc : unimodularMinimum m N < unimodularMinimum m N * ENNReal.ofReal (Real.exp (ε / 2)) := by
    calc unimodularMinimum m N = 1 * unimodularMinimum m N := (one_mul _).symm
      _ < ENNReal.ofReal (Real.exp (ε / 2)) * unimodularMinimum m N := ENNReal.mul_lt_mul_left hI0.ne' hLimitAux.ne hc1
      _ = _ := mul_comm _ _
  obtain ⟨γ₀, hGammaProp⟩ := iInf_lt_iff.1
    (show (⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, scale2 m N (γ k)) < _ from hc)
  obtain ⟨hDetAux4, hP⟩ := iInf_lt_iff.1 hGammaProp
  set P := ∏ k, scale2 m N (γ₀ k) with hPEq
  have hAction4 : ∀ k, 0 < scale2 m N (γ₀ k) := by
    intro k
    refine ENNReal.rpow_pos (hN.pos _ ?_) (hN.finite _).ne
    intro h
    have := Matrix.det_eq_zero_of_row_eq_zero (A := γ₀) k (fun j => by rw [show γ₀ k j = (γ₀ k) j from rfl, h]; rfl)
    rw [hDetAux4] at this; exact one_ne_zero this
  have hTensorPowFinite : ∀ k, scale2 m N (γ₀ k) < ⊤ := fun k =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne
  have hTensorPowPos : ∀ k, 0 < (scale2 m N (γ₀ k)).toReal := fun k => ENNReal.toReal_pos (hAction4 k).ne' (hTensorPowFinite k).ne
  have hPAux : P < ⊤ := ENNReal.prod_lt_top fun k _ => hTensorPowFinite k
  have hPBound : P.toReal = ∏ k, (scale2 m N (γ₀ k)).toReal := ENNReal.toReal_prod _ _
  have hProdPos : 0 < P.toReal := by rw [hPBound]; exact Finset.prod_pos fun k _ => hTensorPowPos k
  have hPStrictBound : P.toReal < (unimodularMinimum m N).toReal * Real.exp (ε / 2) := by
    have := (ENNReal.toReal_lt_toReal hPAux.ne (ENNReal.mul_ne_top hLimitAux.ne ENNReal.ofReal_ne_top)).2 hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  set θ := Real.exp (-(ε / (2 * (n + 1)))) with hθ
  have hTheta : 0 < θ := Real.exp_pos _
  have hThetaLe : θ < 1 := by
    have : 0 < ε / (2 * (n + 1)) := by positivity
    calc θ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hEstimate47 : Real.exp (-(ε / 2)) < θ ^ n := by
    rw [hθ, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    have h2 : (n : ℝ) * (ε / (2 * (n + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let r : Fin n → ℝ := fun k => θ / (scale2 m N (γ₀ k)).toReal
  have hr0 : ∀ k, 0 < r k := fun k => div_pos hTheta (hTensorPowPos k)
  refine ⟨fun k => ((r k : ℝ) : ℂ) • γ₀ k, fun k => ?_, ?_⟩
  · have hAux3 : scale2 m N (((r k : ℝ) : ℂ) • γ₀ k) = ENNReal.ofReal θ := by
      rw [tensor_pow_smul2 m hm N hN.smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le,
        ← ENNReal.ofReal_toReal (hTensorPowFinite k).ne, ← ENNReal.ofReal_mul (hr0 k).le]
      congr 1
      exact div_mul_cancel₀ θ (hTensorPowPos k).ne'
    rw [← scaled_norm_rpow_two_div_eq m hm N, hAux3]
    exact ENNReal.rpow_lt_one ((ENNReal.ofReal_lt_one).2 hThetaLe) (by positivity)
  · have hdx : (Matrix.of fun k => ((r k : ℝ) : ℂ) • γ₀ k).det = (∏ k, ((r k : ℝ) : ℂ)) * γ₀.det := by
      rw [← Matrix.det_mul_column]
      rfl
    rw [hdx, hDetAux4, mul_one, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (hr0 _).le]
    have hProdBound : ∏ k, r k = θ ^ n / P.toReal := by
      simp only [r]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPBound]
    rw [hProdBound, lt_div_iff₀ hProdPos, Real.exp_sub, Real.exp_neg, Real.exp_log hIntegralRealBound]
    have hA : (Real.exp ε)⁻¹ * Real.exp (ε / 2) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    calc (unimodularMinimum m N).toReal⁻¹ / Real.exp ε * P.toReal
        < (unimodularMinimum m N).toReal⁻¹ / Real.exp ε * ((unimodularMinimum m N).toReal * Real.exp (ε / 2)) := by
          gcongr
      _ = Real.exp (-(ε / 2)) := by
          have := hIntegralRealBound.ne'
          have := (Real.exp_pos ε).ne'
          rw [← hA]; field_simp
      _ < θ ^ n := hEstimate47

end minProd_properties

open minProd_properties in
theorem minProd_properties : UnimodularMinimumInput := by
  intro m n N hm hN
  refine ⟨minProd_pos hm hN, minProd_lt_top hN, fun a ha => minProd_smul_scale a ha, minProd_conj_eq,
    fun γ hγ h1 => log_det_le_neg_log_minProd hm hN γ hγ h1, ?_⟩
  intro L _ τ hi ε hε
  obtain ⟨x, hxFamily, hxd⟩ := exists_rows_lt_one_det_gt_exp hm hN ε hε
  have hU : IsOpen ((⋂ k, {x : Fin n → Fin n → ℂ | N (x k) < 1}) ∩
      {x | Real.exp (-Real.log (unimodularMinimum m N).toReal - ε) < ‖(Matrix.of x).det‖}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (hN.continuous.comp (continuous_apply k)) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (Continuous.matrix_det (A := fun x : Fin n → Fin n → ℂ => Matrix.of x) continuous_id))
  obtain ⟨y, hy, hyU⟩ := (dense_matrices_with_entries_in_range τ hi).exists_mem_open hU ⟨x, Set.mem_iInter.2 hxFamily, hxd⟩
  choose g hg using hy
  have hDetAux4 : τ (Matrix.of g).det = (Matrix.of y).det := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [hg]
  have hpos : 0 < ‖τ (Matrix.of g).det‖ := by rw [hDetAux4]; exact (Real.exp_pos _).trans hyU.2
  refine ⟨Matrix.of g, ?_, fun k => ?_, ?_⟩
  · intro h; rw [h, map_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  · have e : (fun j => τ (Matrix.of g k j)) = y k := by funext j; simp [hg]
    rw [e]; exact (Set.mem_iInter.1 hyU.1 k).le
  · have := (Real.lt_log_iff_exp_lt hpos).2 (by rw [hDetAux4]; exact hyU.2)
    linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
