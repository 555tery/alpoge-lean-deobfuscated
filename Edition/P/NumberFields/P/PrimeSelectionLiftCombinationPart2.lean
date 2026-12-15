/- Reading edition
Establishes prime selection for singleton rows with unit or bounded nonzero coefficients
and combines these cases using the basic lift properties.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem x_pos (hU : L.ParameterConditions) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  linarith [hU.size.2.2.2]

private theorem one_le_J2 (hU : L.ParameterConditions) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.sizes2.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := x_pos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem transfer_cost_nonneg (hU : L.ParameterConditions) : 0 ≤ L.transferCost := by
  unfold LiftParameters.transferCost
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [one_le_J2 hU])) (Nat.cast_nonneg _)

private theorem withinBounds_of_bounds (hU : L.ParameterConditions) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hEventually17 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.withinBounds z a (L.S.κ * D + k' * L.transferCost) k := by
  refine ⟨hcard, hEventually17, ha, ?_, hk⟩
  have hHundredLeU : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have hIndexJ := one_le_J2 hU
  have hKappaNonneg : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hkLeU : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hKappaNonneg h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.transferCost ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftParameters.transferCost
    have hUPos : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hkLeU hUPos.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftParameters.top
  nlinarith [mul_le_mul_of_nonneg_left hHundredLeU hl]

private theorem sum_weights_le_of_order (order : LevelWeightNormAndMassLaws) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (orderIndicator (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem unit_weights_frame (P : A.pairConsistencyIndicator) : IsFrameAtPrime P (fun _ _ : Unit => (1 : A.CoordPolynomial)) := by
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem singleton_order_weights_eq_single (j : Fin n) :
    orderIndicator (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [orderIndicator]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [orderIndicator, h', h]

private theorem prime_selection_one_row (basic : BasicLiftProperties) (hBasicBound2 : BasicOrderLiftProperties) (hU : L.ParameterConditions)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.AbcCriteria (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoordPolynomial)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (hBasicBound2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoordPolynomial)) (fun _ => 0) 0 0).1
        unit_weights_frame
    exact ((hBasicBound2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := x_pos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleton_order_weights_eq_single] at hl
    unfold LiftParameters.AbcCriteria
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := transfer_cost_nonneg hU
    push_cast
    linarith

private theorem prime_selection_nonzero_row (basic : BasicLiftProperties) (hBasicBound2 : BasicOrderLiftProperties) (hU : L.ParameterConditions)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.CoordPolynomial) (hδ : δ ≠ 0)
    (hLogBound28 : logNorm2 δ ≤ L.J) :
    L.AbcCriteria (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := prime_selection_one_row basic hBasicBound2 hU hB m hm
  have hx := x_pos hU
  have hDetOne5 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((hBasicBound2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hDetOne5]; exact hδ) (by rw [hDetOne5]; exact hLogBound28)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.CoordPolynomial)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem lift_combination_step : liftCombinationStep := by
  intro house basic hEntireExt order hMoveAgree hAuxStructure hBasicBound2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hYBound hYAux hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := x_pos hU
  have hIndexJ := one_le_J2 hU
  have hYNonneg : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hYBound
  have hLogBound28 : logNorm2 δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hRProp := hR.left_independent_input_proof
  have hW := prime_selection_nonzero_row basic hBasicBound2 hU hB (by omega) m hmn δ hδ hLogBound28
  have hEventually17 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.hundred_le_lam l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardLeN : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hOrderLe : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hSumLeU : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hValAt : L.withinBounds (Sum.elim z fun _ : Unit => 3 * L.x) (orderIndicator (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.transferCost) (c + 2) :=
    withinBounds_of_bounds hU _ _ _ _ _ (by omega) hEventually17 (sum_weights_le_of_order order _ hOrderLe (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hEstimate := ((hBasicBound2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hValAt hW
  have hBoundAt : L.HasLabelSymmetry (Sum.elim z fun _ : Unit => 3 * L.x) (blockDiagWeights w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine hMoveAgree L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hFLeft, hFRight⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hFLeft l
    · rw [hFRight β]
      simp
  have hBoundShift : L.HarmonicBalance (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hCardLeN, hEventually17, hOrderLe, hSumLeU, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := hAuxStructure L hU (Sum.elim z fun _ : Unit => 3 * L.x) (blockDiagWeights w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hBoundShift hm1 hBoundAt
    hYBound hYAux hEstimate
  have hrows : (blockDiagWeights w fun _ _ : Unit => δ) =
      Sum.elim (fun β => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftParameters.AbcCriteria at hg
  rw [hrows] at hg
  have hDetOne5 : (Matrix.of fun b b' : Unit => tripleForm (fun b => blockDiagWeights w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, tripleForm, Fintype.sum_sum_type, blockDiagWeights]
  have hSwapSumLeU :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hAux := withinBounds_of_bounds hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (orderIndicator (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hEventually17
    (sum_weights_le_of_order order _ (fun β => hOrderLe _) hSwapSumLeU) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := hEntireExt L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inr b))
    (orderIndicator (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hAux (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights])
    (by rw [hDetOne5]; exact hδ)
    (by rw [hDetOne5]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      orderIndicator (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = orderIndicator (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [orderIndicator]
    · simp [orderIndicator, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.AbcCriteria (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftParameters.AbcCriteria
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := transfer_cost_nonneg hU
    push_cast
    linarith
  have hUpdateLe : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateSumLe : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((hBasicBound2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights]) hEventually17 (by omega) hUpdateLe
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
