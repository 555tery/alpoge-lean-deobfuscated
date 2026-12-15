/- Reading edition
Uses local trace scaling data with bounded parameters to bound J for a reduced basis
family by an iterated growth factor times datum size.
-/

module
public import P.Arithmetic.C.ChartTableNegativeLocalLogSumBound
public import P.Arithmetic.C.CommonLineClassChartFromLocalScaling
public import P.Arithmetic.T.TracePatternTransferHeightBounds
public import P.Arithmetic.S.SelectiveStackArchimedeanBound
public import P.Arithmetic.T.TraceAndChartPatternSizeBounds
public import P.Arithmetic.R.ReducedBasisExponentialBound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Γ : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ}

theorem LocalTraceScalingData.height_lt_iterated_jump_mul_size2 (hΓ : IsWittGluingLogBound Γ) (hs :
    s.Admissible5) (hb : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Unit} (hV : V.PolynomialSizeBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : LocalTraceScalingData V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((jump2^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : Good Γ := hΓ.1
  have hH : Good (jump2^[7] Γ) := hG.jump_iterate_step_bounded 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := LocalTraceScalingData.exists_common_line_class_chart hG hs hb (fun _ : Unit => h) (Λ := h.to_classWord)
    (fun _ => rfl)
  obtain ⟨hSmooth, hdesc, hbase⟩ := hD ()
  obtain ⟨hRel, hsFamily, hMult⟩ := hdesc.classes_stack_and_matrix_size_bounds hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := LocalTraceScalingData.uniform_infinite_place_line_bounds s c
  have hCoeffMem18 : ∀ l, h.initialData6 l ∈ h.to_classWord := fun l => Or.inl ⟨l, rfl⟩
  have hMemIdeal : ∀ v, h.parameterData v ∈ h.to_classWord := fun v => Or.inr ⟨v, rfl⟩
  have h7 : jump2^[7] Γ b ≤ (jump2^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ jump2^[k] Γ b → x ≤ (jump2^[7] Γ)^[3] b :=
    fun hk hx => (hG.le_jump_iterate_of_le_count hx hk).trans h7
  have hbb' : b ≤ (jump2^[7] Γ)^[3] b := hH.le_growth_iterate 3 b
  have hEightMul2 : 8 * m ≤ (jump2^[7] Γ)^[3] b := hH.val_prod_le_add (show 8 ≤
      (jump2^[7] Γ)^[2] b from hH.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hH.of_le2 2 hmb)
  have h3 : jump2^[3] Γ ((jump2^[7] Γ)^[3] b) ≤ (jump2^[7] Γ)^[4] b := hG.le_succ_iterate_of_le_jump_level (by norm_num) le_rfl
  have h5 : jump2^[5] Γ b ≤ (jump2^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.le_succ_iterate_of_le_jump_level (k := 5) (i :=
        0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have hThreePow : jump2^[3] Γ ((jump2^[7] Γ)^[3] b) ≤ (jump2^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have hLevelBound10 : ((jump2^[3] Γ ((jump2^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((jump2^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 hThreePow
  have hJumpProd : ((jump2^[5] Γ b : ℕ) : ℝ) * (jump2^[3] Γ ((jump2^[7] Γ)^[3] b) : ℕ) ≤ ((jump2^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.val_prod_le_add h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).one_le_size
  have hThree : (0 : ℝ) < jump2^[3] Γ ((jump2^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.jump_iterate_step_bounded 3).lowerTail _)
  have hSK : (V.X ()).size * (jump2^[3] Γ ((jump2^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left hLevelBound10 hS).trans ((mul_comm _ _).le.trans hlt)
  have hSizeProd : (jump2^[5] Γ b : ℕ) * (V.X ()).size * (jump2^[3] Γ ((jump2^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hJumpProd hS).trans hlt
  have hlt' := LineClassChart.negative_local_log_sum_lt hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.one_le_bound3 ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (TraceMatrixPattern.card_le_bound hG hb _))
    ((TraceMatrixPattern.selection_size_bound hG hb h.to_classWord hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) hSmooth
    ⟨hbase.mono (hj (by norm_num) le_rfl), hRel.mono h7, fun _ _ => trivialSize_le _, fun _ _ => trivialSize_le _⟩
    (fun f z hz => (hsFamily f z hz).trans h7) (fun f => (hMult f).trans h7)
    (fun v => ⟨_, hMemIdeal v⟩) (fun w => ⟨_, hCoeffMem18 w.maximalIdeal⟩)
    ((Datum3.log_discriminant_le_size _).trans ((le_div_iff₀ hThree).2 hSK))
    (fun w z hz => by
      have := (hdesc.constraint_coeffs_finite (hCoeffMem18 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.selective_stack_infinite_place_le hG hb hc (hMemIdeal v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ hThree).2 hSizeProd)))
  have hU := h.uCondition
  have hq := h.q_pos
  rw [negative_log_sum_of_rational_values hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.constraint_coeffs_finite (hCoeffMem18 w.maximalIdeal)).2) (fun v => (hc' hdesc (hMemIdeal v)).2)] at hlt'
  have hlog : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [hlog] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have hEightMulLe2 : (8 * m : ℝ) ≤ (jump2^[7] Γ)^[3] b := by exact_mod_cast hEightMul2
  have hMBound2 : (0 : ℝ) < m := by exact_mod_cast hm
  have hbAux4 : V.J () / ((jump2^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((jump2^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.one_le_bound3 ()]) (by linarith) hEightMulLe2
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((jump2^[7] Γ)^[3] b : ℕ) = B at hlt' hbAux4
  linarith only [hlt', hbAux4, mul_le_mul_of_nonneg_right hfr hlq, h.globalCondition]

end ArithmeticCore.FrobeniusProjectiveFiltration
