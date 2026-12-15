/- Reading edition
Computes powers of the grading 2^(−q) as powers of one half, and proves the kernel cycle
statement for twisted coordinate blocks.
-/

import P.Arithmetic.P.PlaceOrdersAndZeroCriteria
import P.Arithmetic.O.OrderedValuationComparison
import P.Arithmetic.D.DirectionalValuationGrowthAssembly
import P.Arithmetic.W.WronskPairAndDeterminantSymmetries

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem affineGrading_pow (q : ℝ) (n m : ℕ) (h : q * n = m) : twoPowNeg q ^ n = (1 / 2) ^ m := by
  rw [twoPowNeg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem kernelCycle_holds : Statement2.SupportPointFromFlatComplex := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB hCore6 hN hR hCBound hkSqMul hFAux hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hZetaSpec8 : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have hNormZeta : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at hNormZeta; exact zero_ne_one hNormZeta
  obtain ⟨p, q, ε, p0, q0, ε0, hEpsRel, e0, e1, e3⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ ExistsOcticWithUniqueSingularRoot.reorderCoordinates (algebraMap K F ζ) i a 0 = a 0 ∧
      ExistsOcticWithUniqueSingularRoot.reorderCoordinates (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      ExistsOcticWithUniqueSingularRoot.reorderCoordinates (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one,
        rfl, by simp [ExistsOcticWithUniqueSingularRoot.reorderCoordinates], by simp [ExistsOcticWithUniqueSingularRoot.reorderCoordinates]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one,
        rfl, by simp [ExistsOcticWithUniqueSingularRoot.reorderCoordinates], by simp [ExistsOcticWithUniqueSingularRoot.reorderCoordinates]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, hNormZeta,
        rfl, by simp [ExistsOcticWithUniqueSingularRoot.reorderCoordinates], by simp [ExistsOcticWithUniqueSingularRoot.reorderCoordinates]⟩
  set b := ExistsOcticWithUniqueSingularRoot.reorderCoordinates (algebraMap K F ζ) i a with hb
  have hbStep : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D b := by
    have h := (hCBound K F D (C.S C.root).projectedUnitValuation (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).alpha_grade_zero_projection hZetaSpec8 hS (i, false)).1
    simpa [ExistsOcticWithUniqueSingularRoot.selectedColumn, ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic] using h
  have hAnalytic2 : ∀ j, a j ≠ 0 := hS.ne
  have hMapEpsNeZero : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have hRatioAux8 : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, e3, mul_div_mul_left _ _ hMapEpsNeZero, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := PlaceOrders.exists_place_zero_of_wronsk_ne_zero hD (hbStep.ne 3)
      (hbStep.exists_nondegenerate_index 0 3 (by decide))
  have evalCoeffs_ne_zero : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (hAnalytic2 j)
  have unitCoord : u (algebraMap K F ε) = 1 := PlaceOrders.place_const_eq_one6 hu ε0
  have huZeroLtQ : u (a 0) < u (a q) := by
    have h := mul_lt_mul_right_of_ne_zero2 hu0 ((Valuation.ne_zero_iff u).2 (hbStep.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (hbStep.ne 3), one_mul, e0, e3, map_mul, unitCoord, one_mul] at h
    exact h
  have hq : u (a q) = n746359 u a := (max_eq_right huZeroLtQ.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = n746359 u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) huZeroLtQ.ne
  have huRatioOne : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (evalCoeffs_ne_zero u q)]
  have huZeroLtP : u (a 0) < u (a p) := hp ▸ hq ▸ huZeroLtQ
  have hRatioGtOne : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := mul_lt_mul_right_of_ne_zero2 h (inv_ne_zero (evalCoeffs_ne_zero u 0))
    rwa [mul_inv_cancel₀ (evalCoeffs_ne_zero u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := PlaceOrders.exists_const_sub_lt_one_of_nontrivial_place hC hu (div_ne_zero (hbStep.ne 0)
      (hbStep.ne 3)) hu0 huRatioOne.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, huRatioOne] at huc
    exact lt_irrefl _ huc
  have hPhiMem : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, hAuxBound6⟩ := hCore6.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, hPhiMem 0, (PlaceOrders.order_pos_of_val_lt_one hu (hAnalytic2 0) z).ne'⟩
    · exact ⟨a q, hPhiMem q, (PlaceOrders.order_neg_of_one_lt_val hu (hAnalytic2 q) (z.trans_lt huZeroLtQ)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ ExistsOcticWithUniqueSingularRoot.comparisonList D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [ExistsOcticWithUniqueSingularRoot.comparisonList]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ ExistsOcticWithUniqueSingularRoot.pairing_radical_bound D ((C.S x).δ d) a
      (algebraMap K F ζ) := fun j k =>
    PlaceOrders.ratio_mem_closure (by norm_num) (ha j) (ha k)
  have weight_const_eq_mul_sum : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (hAuxBound6.1 _ (mem p q)).2 c c0 huc
  have signedEncodedMonomial : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (hRatioGtOne j h)) ((hAuxBound6.1 _ (mem j 0)).1 z)
    have := mul_lt_mul_right_of_ne_zero2 h1 (evalCoeffs_ne_zero w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (evalCoeffs_ne_zero w 0)] at this
  have hwEpsOne : w (algebraMap K F ε) = 1 := by
    rw [hw, dirValuation_eq_base_of_order_zero (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [hEpsRel, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [hEpsRel, norm_one])
  have hPair2 : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, hwEpsOne, one_mul]; exact signedEncodedMonomial p huZeroLtP
  have hLt03 : w (b 0) < w (b 3) := by rw [e0, e3, map_mul, hwEpsOne, one_mul]; exact signedEncodedMonomial q huZeroLtQ
  have two_mul_dist_le_of_geodesics : w 2 = (C.S x).projectedUnitValuation 2 := by
    rw [hw]; exact dirValuation_eq_base_of_order_zero (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have hwTwoLtOne : w 2 < 1 := by rw [two_mul_dist_le_of_geodesics]; simpa using (C.S x).small
  have hDataZ : ExistsOcticWithUniqueSingularRoot.AdmissiblePairBounds D w ((C.S x).δ d) b X := ((hFAux x).1.2.2.2 d).1
  have hL : w 2 * ExistsOcticWithUniqueSingularRoot.pairNormalizedMinorBound D w b ^ 2 ≤
      X := by rw [two_mul_dist_le_of_geodesics, hw, (hFAux x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := ordered_valuation_comparison hwTwoLtOne hbStep hPair2 hLt03 hDataZ hL
  have hwBThreeNeZero : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hbStep.ne 3)
  have hwBOneEq : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← weight_const_eq_mul_sum, e1, e3, map_mul, map_mul, map_mul, hwEpsOne, one_mul, one_mul, map_inv₀,
        inv_mul_cancel_right₀ (evalCoeffs_ne_zero w q)]
  have counting_curve_of_bounded_locus : w (algebraMap K F c) < 1 := lt_of_mul_lt_mul_right2 (by rw [one_mul, ← hwBOneEq]; exact f1)
  have counting_curve_of_paired_locus : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine le_of_mul_le_mul_left_ne_zero (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 hwBThreeNeZero)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [hwBOneEq, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).projectedUnitValuation (algebraMap K F c) := by
    rw [hw]; exact dirValuation_eq_base_of_order_zero (C.S x) d ((C.S x).const d c)
  have hcSmall2 : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (counting_curve_of_bounded_locus.trans_le this))
  have hNormTwoLeCPow : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← two_mul_dist_le_of_geodesics, map_pow, map_pow, ← wι]; exact counting_curve_of_paired_locus)
  rw [h2, norm_pow] at hNormTwoLeCPow
  have exists_split_char : twoPowNeg (1 / 4) ^ 4 = 1 / 2 := by rw [affineGrading_pow (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [hRatioAux8]; exact huc,
      le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (exists_split_char ▸ hNormTwoLeCPow),
    hcSmall2.le⟩

end ArithmeticCore.GaussNorm
