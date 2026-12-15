/- Reading edition
Computes the canonical order of a frame at a place as the order of f minus one whenever
the frame derivation sends f to one and f has nonzero order.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

namespace CanonicalOrderFormula

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem order_zero11 (P : Place5 k F) : P.order3 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold Place5.order3
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold Place5.idealOrder2
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem order_deriv_eq_order_sub_one (hc : FunctionFieldInputs) [IsCurveFunctionField k F] [CharZero k] (P : Place5 k F) (z f : F)
    (D : Derivation k F F) (hz : P.order3 z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.order3 f ≠ 0) (hf : f ≠ 0) : P.order3 (D f) = P.order3 f - 1 := by
  have h1 : P.order3 (1 : F) = 0 := by simpa using hc.valZero k F P 1 one_ne_zero
  have hc1 : P.laurentCoeff z 0 1 = 1 :=
    (hc.latticeSpec k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have hDerivative := (hc.latticeFrame k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at hDerivative
  have hLow4 : ∀ i < P.order3 f - 1, P.laurentCoeff z i (D f) = 0 := by
    intro i hi
    rw [hDerivative i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.laurentCoeff z (P.order3 f - 1) (D f) ≠ 0 := by
    rw [hDerivative, show P.order3 f - 1 + 1 - P.order3 f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.order3 f - 1 - 0 + 1 = P.order3 f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.latticeWitness k F P z f hz hf).2
  obtain ⟨hlt, hNonzero⟩ := hc.latticeWitness k F P z (D f) hz hDf
  rcases lt_trichotomy (P.order3 (D f)) (P.order3 f - 1) with h | h | h
  · exact absurd (hLow4 _ h) hNonzero
  · exact h
  · exact absurd (hlt _ h) htop

theorem canonical_order_eq_of_deriv_eq_one (hc : FunctionFieldInputs) [IsCurveFunctionField k F] [CharZero k] (X : Frame k F) (P : Place5 k F) (f : F)
    (hf : X.D f = 1) (hn : P.order3 f ≠ 0) : X.K P = P.order3 f - 1 := by
  obtain ⟨z, hz⟩ := hc.valNeZero k F P
  have hInput5 : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, order_zero11] at hz
      exact zero_ne_one hz
    · rw [hc.valZero k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.valMul2 k F z hInput5
  have hProdBound : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.valInv k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.existence3 k F P _ _ (left_ne_zero_of_mul_eq_one hProdBound)
    (right_ne_zero_of_mul_eq_one hProdBound)
  rw [hProdBound, show P.order3 (1 : F) = 0 by simpa using hc.valZero k F P 1 one_ne_zero] at hmul
  have hd := order_deriv_eq_order_sub_one hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one hProdBound) hn hfNe
  rw [hc.valSub2 k F X P z hz]
  omega

end CanonicalOrderFormula

open IntermediateField CanonicalOrderFormula

theorem finite_level_order_criterion : FiniteLevelOrderCriterion := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : IsCurveFunctionField L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, hValEq⟩ := hπ
  have key : ∀ c : L, size2 (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      size2 (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.positiveOrderInf N := by
    intro c hNonzero
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, hValEq b] at hNonzero ⊢
    have hn : (π b).order3 (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at hNonzero
      simp at hNonzero
    rw [canonical_order_eq_of_deriv_eq_one hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have hLeOne2 : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [size2] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le hLeOne2 hcle))
    have hlg : 0 ≤ size2 (b.1 t) := by
      simp only [size2, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end ArithmeticCore.ValuedFunctionFields
