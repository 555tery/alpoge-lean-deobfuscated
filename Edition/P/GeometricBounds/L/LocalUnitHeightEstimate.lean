/- Reading edition
Combines optional-label counting, addition laws, and bounds on local unit heights to
obtain an estimate for a lifted growth function.
-/

import P.GeometricBounds.C.CoordinateFieldPairsAndPlaceTransfer

namespace ArithmeticCore.MilnorWood2.Cone
open StatementData NumberField ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

theorem estimate_from_local_unit_heights : EstimateFromLocalUnitHeights := by
  intro present slot_optional_label_card_le G G' hL additionLawsExistIff values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, hFrameCond⟩ := present.exists_generating_tuple X hs
  have h₁ : s ≤ G^[2] s := hG.le_growth_iterate 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := two_mul_add_two_le_iterate_two hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.growth_le_step le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := DifferentialField.to_pair_size_and_coordinate_conditions h₀ hx top hT (s := G^[2] s) ⟨hFrameCond.1.trans h₂, fun b => alg_of_size_mono2 h₂ (hFrameCond.2 b)⟩
  have gen : Main7.ContainsAlgebraicElementsOfSize (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : RationalPoint2 X.K E) := fun f hf =>
    hz f (alg_of_size_mono2 h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (alg_of_size_mono2 h₃ hf)).2.1 b
  have inv : AlgOfSize2 s X.τ b → AlgOfSize2 (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ alg_of_size_mono2
    (hG.up (i := 1) le_rfl (by norm_num)) (additionLawsExistIff.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * placeVolumeSum X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := slot_optional_label_card_le E
  have mono : Real.log (w.bound (factorialPNat (G (G^[2] s)))) ≤ Real.log (w.bound (factorialPNat (G' s))) := by
    obtain ⟨c, hc⟩ : factorialPNat (G (G^[2] s)) ∣ factorialPNat (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (factorialPNat (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, hlog⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨hWitness, hinv⟩ := val hb (alg_of_size_mono2 h₁ hsize)
  · obtain ⟨u, i, hu, hIndexJ, h⟩ := pair _ (X.toPair2 x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ alg_of_size_mono2 h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO hTMem8 => (hlog O hO hTMem8).imp fun u hu => ⟨0, by rw [DifferentialField.to_pair_log_jacobian_eq]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [norm_eq3, endpoint_bound_eq_overlap_integrals, val_eq_measure] using (hw j).trans (bound w _ 1).1
    simp only [DifferentialField.to_pair_log_jacobian_eq, norm_eq3, endpoint_bound_eq_overlap_integrals, val_eq_measure, complete_factorial_eq] at hIndexJ h
    refine ⟨u, ⟨fun l => alg_of_size_mono2 h₃ (hT ▸ hu l), hIndexJ⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 hWitness)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have hNonzero := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul hNonzero) (right_ne_zero_of_mul hNonzero), Real.log_pow] at hl
    have hc : w.nonUnitLogNorm (z.val ∘ u) ≤ w.logNorm2 := by
      unfold IndexSet.nonUnitLogNorm
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold DifferentialField.localFrameContribution
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.toPair2 x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ alg_of_size_mono2 h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO hTMem8 => (hreg O hO hTMem8).imp
        fun u hu => ⟨hu.1, by rw [DifferentialField.to_pair_log_jacobian_eq]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [norm_eq3, val_eq_measure] using hw j
    refine ⟨u, ⟨fun l => alg_of_size_mono2 h₃ (hT ▸ hu.1 l), DifferentialField.to_pair_log_jacobian_eq h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [DifferentialField.to_pair_log_jacobian_eq, norm_eq3, endpoint_bound_eq_overlap_integrals, complete_non_unit_log_norm_eq, val_eq_measure, complete_factorial_eq, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.unitEdge z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end ArithmeticCore.MilnorWood2.Cone
