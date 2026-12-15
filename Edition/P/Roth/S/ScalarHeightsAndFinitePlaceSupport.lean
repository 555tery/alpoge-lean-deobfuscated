/- Reading edition
Relates normalized heights to standard number field heights and bounds the normalized sum
of log ideal norms where a nonzero scalar has absolute value different from one.
-/

module
public import P.Roth.B.BivariateExponentGapStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem relative_log_height_eq_mul_height3 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight2 x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem affine_height_eq_log_height_div_finrank {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight2 x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight2, relative_log_height_eq_mul_height3 hx, logHeight_eq_log_mulHeight]

private theorem singleton_form_height_eq_log_height (a : K) :
    formHeight2 ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have hNonzero : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change affineHeight2 ![1, a] = _
  rw [affine_height_eq_log_height_div_finrank hNonzero, logHeight₁_eq_logHeight, logHeight_swap]

private theorem finrank_cast_pos2 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

private theorem abs_norm_le_of_one_lt_finite_place (v : FinitePlace K) {x : K} (h : 1 < v x) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v x := by
  rw [← FinitePlace.norm_embedding_eq v x] at h ⊢
  set y := FinitePlace.embedding v.maximalIdeal x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    have : ‖y‖ = 0 := by rw [FinitePlace.norm_def, h0]; simp
    rw [this] at h
    exact absurd h (by norm_num)
  have key : (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ≤
      WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal) (Valued.v y) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ hy]
    conv_lhs => rw [← zpow_one (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal)]
    apply zpow_le_zpow_right₀ (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal).le
    simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
      WithZero.lt_unzero_iff] using Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def]
  exact_mod_cast key

private theorem finite_pos_log_sum_le_log_height (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem log_norm_indicator_le_pos_log_add_inv (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    (if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ≤
      Real.posLog (v a) + Real.posLog (v a⁻¹) := by
  have h0 : 0 ≤ Real.posLog (v a) := Real.posLog_nonneg
  have hAtZero : 0 ≤ Real.posLog (v a⁻¹) := Real.posLog_nonneg
  have hN : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (Nat.zero_lt_one.trans this)
  split_ifs with h1
  · have hpos : 0 < v a := FinitePlace.pos_iff.2 ha
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hinv : 1 < v a⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ hpos |>.2 hlt
      have hle := Real.log_le_log hN (abs_norm_le_of_one_lt_finite_place v hinv)
      have e : Real.posLog (v a⁻¹) = Real.log (v a⁻¹) :=
        Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hinv.le)
      rw [← e] at hle
      linarith
    · have hle := Real.log_le_log hN (abs_norm_le_of_one_lt_finite_place v hgt)
      have e : Real.posLog (v a) = Real.log (v a) :=
        Real.posLog_eq_log (by rw [abs_of_pos hpos]; exact hgt.le)
      rw [← e] at hle
      linarith
  · linarith

private theorem support_log_sum_le_twice_form_height {a : K} (ha : a ≠ 0) :
    (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight2 ![a] := by
  have hS : (Function.mulSupport fun v : FinitePlace K => v a).Finite :=
    FinitePlace.hasFiniteMulSupport ha
  have hf : Function.HasFiniteSupport fun v : FinitePlace K =>
      (if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    refine hS.subset fun v hWitness => ?_
    by_contra h
    exact hWitness (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [h])
  have hg1 : Function.HasFiniteSupport fun v : FinitePlace K => Real.posLog (v a) := by
    refine hS.subset fun v hWitness => ?_
    by_contra h
    exact hWitness (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [h])
  have hg2 : Function.HasFiniteSupport fun v : FinitePlace K => Real.posLog (v a⁻¹) := by
    refine hS.subset fun v hWitness => ?_
    by_contra h
    exact hWitness (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [map_inv₀, h])
  have hsum : (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ≤
      ∑ᶠ v : FinitePlace K, (Real.posLog (v a) + Real.posLog (v a⁻¹)) :=
    finsum_le_finsum hf (hg1.add hg2) fun v => log_norm_indicator_le_pos_log_add_inv v ha
  rw [finsum_add_distrib hg1 hg2] at hsum
  have h1 := finite_pos_log_sum_le_log_height a
  have h2 := finite_pos_log_sum_le_log_height a⁻¹
  rw [logHeight₁_inv] at h2
  rw [singleton_form_height_eq_log_height, div_le_iff₀ finrank_cast_pos2]
  have hd := finrank_cast_pos2 (K := K)
  rw [show 2 * (logHeight₁ a / (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ) =
    2 * logHeight₁ a by field_simp]
  linarith

theorem scalar_height_and_support_bounds : HeightProperties := by
  intro K _ _
  have hd := finrank_cast_pos2 (K := K)
  refine ⟨fun a b => ?_, fun a i _ => ?_, fun a b => ?_, fun n x i j hj => ?_,
    fun a ha => support_log_sum_le_twice_form_height ha⟩
  · rw [singleton_form_height_eq_log_height, singleton_form_height_eq_log_height, singleton_form_height_eq_log_height, ← add_div]
    exact div_le_div_of_nonneg_right (logHeight₁_mul_le a b) hd.le
  · rw [singleton_form_height_eq_log_height, singleton_form_height_eq_log_height, logHeight₁_zpow, mul_div_assoc]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  · rw [singleton_form_height_eq_log_height, singleton_form_height_eq_log_height, singleton_form_height_eq_log_height]
    have h := logHeight₁_add_le a b
    rw [NumberField.totalWeight_eq_finrank] at h
    rw [div_le_iff₀ hd]
    have e : (logHeight₁ a / (Module.finrank ℚ K : ℝ) + logHeight₁ b / (Module.finrank ℚ K : ℝ) +
        Real.log 2) * (Module.finrank ℚ K : ℝ) =
        (Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ a + logHeight₁ b := by
      field_simp
      ring
    rw [e]
    exact h
  · have hx : x ≠ 0 := fun h => hj (by rw [h]; rfl)
    have hc : (![x i, x j] : Fin 2 → K) = x ∘ ![i, j] := by
      ext k
      fin_cases k <;> rfl
    rw [singleton_form_height_eq_log_height, logHeight₁_div_eq_logHeight, hc, affine_height_eq_log_height_div_finrank hx]
    exact div_le_div_of_nonneg_right (logHeight_comp_le _ _) hd.le

end ArithmeticCore.Roth2.Subspace2
