/- Reading edition
Combines coefficient estimates and repeated order reductions for a weighted integral
presentation, then removes the auxiliary block to complete the final lifting step.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

private theorem house_le_exp_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (logHouse x) := by
  unfold logHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem singleton_frame_of_exists_one {A : LocalExpansionData} {C : Type} (ω : C → A.CoordPolynomial) (h : ∃ b, ω b = 1)
    (P : A.pairConsistencyIndicator) : IsFrameAtPrime P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem mul_exp_le_exp_sub_step_mul {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (hSumLe44 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpLe : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have hExpSplit : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have hExpMul : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [hExpMul, hExpSplit]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem iterate_auxiliary_order_reduction (hLogHouse2 : LogNormAndHouseBounds) (hDecrementLift : DecrementOrderLift) {A : LocalExpansionData} {n : ℕ}
    (L : LiftParameters A n) (hU : L.ParameterConditions) {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoordPolynomial) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hEventually17 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hIndexJ : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (hXLe4 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDLe23 : 4 * D ≤ L.U * L.J)
    (h0 : L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (blockDiagWeights (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (blockDiagWeights (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have hHouseOne2 : logHouse (1 : A.CoordPolynomial) ≤ L.J := by
    have h1 := (hLogHouse2 (1 : A.CoordPolynomial) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hCard21 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hGapNonneg : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k ihK =>
    intro hk
    have hkSuccLe : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hDiffNonneg : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) hGapNonneg
      linarith
    have hDiffLe : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) hGapNonneg
      linarith
    have h := hDecrementLift L hU hbase (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (blockDiagWeights (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hCard21]; omega, hEventually17, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hDiffNonneg]; linarith, by omega⟩
      (by rw [hCard21]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hHouseOne2 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (ihK (by omega))
    · have hUpdateEq : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [hUpdateEq] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [blockOfSubmodules] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [tripleForm, blockDiagWeights, Pi.single_apply, squarefreeMonomialDerivative]

private theorem remove_zero_order_auxiliary_block (hStepLemma : BasicOrderLiftProperties) {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n)
    (hU : L.ParameterConditions) {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.CoordPolynomial) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (hEventually17 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (blockDiagWeights (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.AbcCriteria (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have hCard21 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hBound := ((hStepLemma L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((hStepLemma L hU _ _ _ _ _).2 hBound).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights])
    hEventually17 (by rw [hCard21]; omega) (by intro; simp; omega) (by simp; omega)

private theorem final_lift_parameter_bounds {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n) (hU : L.ParameterConditions) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hUGe : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have hOneLePow : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hUGe, by exact_mod_cast hU.sizes2.2.1, by exact_mod_cast hU.sizes2.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

theorem lift_final_step : liftFinalStep := by
  intro hLogHouse2 hOrder hMoveBlocks hAnalytic hDecrementLift hRelation hStepLemma A n L hU H T G c₀ hSizeParams C _ _ ω z hHouseOneLe
    hω hcard hxz hzJ
  obtain ⟨hUGe, hn1, hUpperBound, hUx, hJx, hWitnessSpec⟩ := final_lift_parameter_bounds L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have hJNonneg : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hDegErrNonneg : 0 ≤ degreeErrorConstant A.F := (hLogHouse2 (1 : A.CoordPolynomial) 1).2.2.2.2.2.2.2.1
  have hFourHLeJ : 4 * H ≤ L.J := hSizeParams.size.1
  have hTNonneg : 0 ≤ T := hSizeParams.size.2.1
  have hFourSumLeJ : 4 * ((n : ℝ) ^ 5 * logApproximationScale A.F + degreeErrorConstant A.F + 2 * T) ≤ L.J :=
    hSizeParams.size.2.2.1
  have hLogTermNonneg : 0 ≤ (n : ℝ) ^ 5 * logApproximationScale A.F := mul_nonneg (by positivity) hSizeParams.size.2.2.2
  have hNPos : 0 < n := hU.sizes2.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := hSizeParams.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have hNLeM : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [hSizeParams.count.2]
  have hThirtyEq : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have hTwelveEq : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have hCard21 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hCardLeR : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have hXLeBlock : ∀ I : Finset (Fin G.r), L.x ≤ blockOfSubmodules L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (hCardLeR I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (hCardLeR I) hx0
    unfold blockOfSubmodules
    nlinarith
  have hEventually17 : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [hXLeBlock I, hxz]
  have hHouseOne2 : logHouse (1 : A.CoordPolynomial) ≤ L.J := by
    have h1 := (hLogHouse2 (1 : A.CoordPolynomial) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [hThirtyEq]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (hStepLemma L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (singleton_frame_of_exists_one ω hHouseOneLe)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hSuccLeN : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := hRelation L hU G c₀ hSizeParams (j + 1) hj
    rw [hTwelveEq] at hX
    have hMulLe : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logApproximationScale A.F + degreeErrorConstant A.F + 2 * T with hE
    set slack3 := L.J - z - degreeErrorConstant A.F - T - (4 * (G.r : ℝ) + 3) * L.x with hPowBound24
    have hWidthNonneg : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have hSlackLower : L.U ^ 15 * L.x ≤ slack3 := by linarith
    have hSlackLeTwoJ : slack3 ≤ 2 * L.J := by linarith
    have hSumLe44 : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have hMoved := hMoveBlocks L hU (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      slack3 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.CoordPolynomial) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : logHouse ((N : A.CoordPolynomial) * ω b) ≤ slack3 + degreeErrorConstant A.F := by
            have h1 := (hLogHouse2 (N : A.CoordPolynomial) (ω b)).2.2.1
            have h2 := (hLogHouse2 (1 : A.CoordPolynomial) 1).2.2.2.2.2.2.1 N slack3 (by linarith [hSlackLower]) hN
            linarith [hω b]
          exact mul_exp_le_exp_sub_step_mul (hwt I) ((house_le_exp_log_house _).trans (Real.exp_le_exp.mpr hlh)) hPowBound24 hSumLe44
            (by linarith) (hCardLeR I)
        · have h1 : tripleForm (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) α c = (N : A.CoordPolynomial) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have hScaledBound := mul_le_mul_of_nonneg_right hUpperBound hJNonneg
    have hScaledFirst := mul_le_mul_of_nonneg_right hn1 hJNonneg
    have hRhsNonneg : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right hSuccLeN hJNonneg]
    have hZELeHalfJ : z + E ≤ L.J / 2 := by linarith
    have hJMulNonneg : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have hJMulLe : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) hZELeHalfJ (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (blockDiagWeights (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((hStepLemma L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, hEventually17, ?_, ?_, ?_⟩
      · rw [hCard21]
        omega
      · refine ((hOrder L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have hUPos : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.transferCost ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold LiftParameters.transferCost
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg hRhsNonneg hJMulNonneg)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have hLamScaled := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold LiftParameters.top
        linarith
      · omega
    have hSumNonneg14 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg hRhsNonneg hJMulNonneg
    have hAnalyticBlock := hAnalytic L hU (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (blockDiagWeights (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) slack3
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [hCard21]; omega, hEventually17,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg hSumNonneg14]; exact hDs, by omega⟩ rfl hMoved hSlackLower hSlackLeTwoJ hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at hAnalyticBlock
    have hTotalBound : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logApproximationScale A.F + T) +
        (j : ℝ) * (z + E) - slack3 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [hPowBound24, hE]
      push_cast
      ring
    have hTermNonneg17 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hStep := iterate_auxiliary_order_reduction hLogHouse2 hDecrementLift L hU G hSizeParams.base.1 ω z _ _ j (by omega) hEventually17 hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [hTotalBound]; exact hTermNonneg17)
      (by linarith) hAnalyticBlock j le_rfl
    have hMainStep := remove_zero_order_auxiliary_block hStepLemma L hU G ω z _ _ j (by omega) hEventually17 hj (by omega) hStep
    have hsub := ((hStepLemma L hU _ _ _ _ _).2 hMainStep).2.1
    refine ((hStepLemma L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have hWidthLeUPow : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at hTotalBound ⊢
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
