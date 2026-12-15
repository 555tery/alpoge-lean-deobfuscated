/- Reading edition
Derives the compatibility conditions for six local orders and bounds their sum in terms of
a common upper bound and the transfer cost.
-/

import P.Arithmetic.L.LeftCaseAuxiliaryIntegerConstruction

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace FinitePlaceTripleReduction

variable {F : Type} [Field F] [NumberField F]

theorem six_orders_compatible_and_sum_le {r : ℕ} (f : RelationIndex3 r) {m δ y u w hOne budget3 : ℕ} (hMemAll :
    AdmissibleScale f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (hOne : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ budget3) (hOneLe32 : 1 ≤ budget3) (hDeltaLeN2 : 3 * δ ≤ budget3)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ hOne + u = δ + w
      else w = u + m ∧ hOne + f.k * y = δ + 1 + m) :
    f.OrderConditions o (o 0 + o 1 - transferCost f m δ y) ∧ ∑ s, o s ≤ 6 * (budget3 : ℝ) + 3 * (transferCost f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, hLoc5, -, hShiftLift2⟩ := hMemAll
  unfold transferCost
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at hShiftLift2 hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at hShiftLift2 hE ⊢
    rw [hP] at hLoc5 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hELocal : (hOne : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : hOne ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast hLoc5
    have hRenamed : (hOne : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have hEstimate46 : (2 * u + m : ℝ) ≤ budget3 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * hRenamed - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl hELocal ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl hELocal ⊢
      linarith
  · simp only [hs, if_true] at hShiftLift2 hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := hShiftLift2
    obtain ⟨hw1, hWeightAux4, hE⟩ := hL
    have hYw : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have hTwoLeOne : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast hWeightAux4
    have hRenamed : (hOne : ℝ) + u = δ + w := by exact_mod_cast hE
    have hEstimate46 : (2 * u : ℝ) ≤ budget3 := by exact_mod_cast (by omega : 2 * u ≤ budget3)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * budget3 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * budget3)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * hRenamed
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end FinitePlaceTripleReduction

open FinitePlaceTripleReduction in
theorem finite_place_estimate_of_auxiliary_data : FinitePlaceTripleReduction := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, hLBound, hLDef, hNonneg, hrel, hBoundedPi, hComm4, hCount5, hcLe3, hf3,
      hFixQ, evenLinearForm, fn, hFixPair, hValEq⟩ :=
    exists_left_auxiliary_integers hR hT hL hP hB hf hS
  obtain ⟨hLowerBound, hlNonempty, hThetaBound15, hTailBound5, hsum⟩ := pair_ne_zero_and_log_house_and_order_bounds hB f.eventual_base_mem
  have hθ := theta_nonneg_of_level_downward_closed hB
  have hw : f.lossWeight = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (localAssignment a b ![π ^ f.e, E, n, 1, A]) f.selectedLinearForm = ![a, b, a + b] f.eventual_base_mem := by
    unfold RelationIndex3.selectedLinearForm; generalize f.eventual_base_mem = j; fin_cases j <;> simp [localAssignment]
  have hsnd : aeval (localAssignment a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.eventual_base_mem := by
    unfold RelationIndex3.snd; generalize f.eventual_base_mem = j; fin_cases j <;> simp [localAssignment]
  have hCoord2 : ∀ i, aeval (localAssignment a b ![π ^ f.e, E, n, 1, A]) (f.constraintVariable i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [RelationIndex3.constraintVariable, localAssignment]
  have hunit : aeval (localAssignment a b ![π ^ f.e, E, n, 1, A]) f.scaleParameter = 1 := by
    unfold RelationIndex3.scaleParameter; split_ifs <;> simp [hCoord2]
  have htop : aeval (localAssignment a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold RelationIndex3.top; rw [hLDef]; split_ifs <;> simp [hCoord2, hfst, hsnd]
  have hEvalEq6 : ∀ s, aeval (localAssignment a b ![π ^ f.e, E, n, 1, A]) (f.tripleForm s) =
      ![![a, b, a + b] f.eventual_base_mem, ![b, a, a] f.eventual_base_mem, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [RelationIndex3.tripleForm, hfst, hsnd, htop, hCoord2]
  have sY : logHouse (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc logHouse (π ^ f.e) ≤ f.e * logHouse π := log_house_pow_le3 _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨hFixQ, sY⟩
    · exact ⟨evenLinearForm, hComm4⟩
    · exact ⟨fn, hCount5⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [log_house_one3] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨hFixPair, by simpa using hcLe3⟩
  · simp only [RelationIndex3.constraintPolynomial, map_sub, map_pow, map_mul, hCoord2, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [hEvalEq6]
    fin_cases s
    · exact ⟨hLowerBound, by simpa [RelationIndex3.formWeight] using hThetaBound15⟩
    · exact ⟨hlNonempty, by simpa [RelationIndex3.formWeight] using hTailBound5⟩
    · exact ⟨hLBound, by simpa [RelationIndex3.formWeight] using hf3⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [RelationIndex3.formWeight, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [RelationIndex3.formWeight, hw]
      simpa using hComm4
    · refine ⟨hn, ?_⟩
      simp only [RelationIndex3.formWeight, hw]
      simpa using hCount5
  · intro v hWitness
    obtain ⟨hSMem5, hm, hMemAll⟩ := hS v hWitness
    obtain ⟨hValPi, hNormV, hvProp⟩ := hValEq v hWitness
    have hpo : finiteOrders f a b ![π ^ f.e, E, n, 1, A] v =
        ![((primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + m v : ℕ) : ℝ), (primeMultiplicity2 v (![b,
            a, a] f.eventual_base_mem) : ℝ), (primeMultiplicity2 v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (primeMultiplicity2 v E : ℝ), ((differentOrder v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold finiteOrders
      rw [hEvalEq6]
      fin_cases s <;> simp [hm, order_pow6 v hπ, hValPi, hNormV]
    have hValSum : primeMultiplicity2 v n + primeMultiplicity2 v L = f.k * primeMultiplicity2 v π +
        (primeMultiplicity2 v E + primeMultiplicity2 v (![b, a, a] f.eventual_base_mem)) := by
      have := congrArg (primeMultiplicity2 v) hrel
      rwa [order_mul12 v hn hLBound, order_mul12 v (pow_ne_zero _ hπ) (mul_ne_zero hE hlNonempty), order_pow6 v hπ,
        order_mul12 v hE hlNonempty] at this
    have hOneLe32 : 1 ≤ primeMultiplicity2 v (a * b * (a + b)) := (mem_ideal_pow_iff_le_order v hB.eq.2 1).1 (by rwa [pow_one])
    refine six_orders_compatible_and_sum_le f hMemAll _ hpo ?_ hOneLe32 (three_mul_le_valuation_triple_product hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, hShiftLift2⟩ := hMemAll
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at hLDef hShiftLift2 ⊢
        subst hLDef
        rw [hm, hValPi, hNormV] at hValSum
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at hValSum ⊢
        omega
      · simp only [hs, if_true] at hShiftLift2 ⊢
        obtain ⟨-, -, hk, hy⟩ := hShiftLift2
        rw [hValPi, hNormV, hk, hy] at hValSum
        obtain ⟨h1, h2⟩ := hvProp hs
        exact ⟨h1, h2, by omega⟩

end ArithmeticCore.Flat.ExplicitAbc
