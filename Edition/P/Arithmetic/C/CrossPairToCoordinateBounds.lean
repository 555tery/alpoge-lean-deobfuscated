/- Reading edition
Combines cross-pair estimates with identities for logarithmic derivatives of coordinate
ratios and seventh-power expressions to derive coordinate bounds under the stated
auxiliary hypotheses.
-/

import P.Arithmetic.F.FourTermMaximalPairsAtTwo

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def selectedSeventhPowerTerm (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if FirstTwoBelowLast w v then (if w (logDeriv2 D (v 0 / v 1)) < w (logDeriv2 D (v 0 / v 3)) then (v 3 /
      v 1) ^ 2 * weightedLogDerivSeventhPower D v 2 3 1
    else (weightedLogDerivSeventhPower D v 1 3 3)⁻¹ * weightedLogDerivSeventhPower D v 0 1
        3 ^ 2) else weightedLogDerivSeventhPower D v 2 3 1

theorem NondegenerateSolution.log_deriv_ratio_sub_and_weighted_sum {v : Fin 4 → F} (s : NondegenerateSolution D v) :
    logDeriv2 D (v 0 / v 1) = logDeriv2 D (v 0 / v 3) - logDeriv2 D (v 1 / v 3) ∧
    v 0 * logDeriv2 D (v 0 / v 3) + v 1 * logDeriv2 D (v 1 / v 3) + v 2 * logDeriv2 D (v 2 / v 3) = 0 := by
  have h := congrArg D s.sum_four_eq_zero
  simp only [map_add, map_zero] at h
  simp only [log_deriv_div10 (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.sum_four_eq_zero

theorem dim_le_of_le20 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b :=
  ((le_iff_dim_lt_or_eq_and_order_ge2 ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem eq_neg_mul_div_of_linear_relation {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy :
    y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem seventh_power_ratio_identity {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem coordinate_bounds_of_cross_pair : AuxiliaryBoundsReduction := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, IsDerivativeControlParameter2 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.localSpec x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (two_small_all_dirs _).1 (C.S x).alpha_grade_zero_projection h.1
  choose q0 hq using hq
  have firstCost := s.comp_perm σ
  have hyPolar := fun x d => hL.2.1 K F D u s _ _ _ ((two_small_all_dirs (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have relIndex_ne_zero3 := fun x d k => radius_attainment_iff_mem_source_set hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have CoordinateFieldData := fun x d => dyadic_pair_cases_of_two_indices hA hB' hC hD hL firstCost
      ((two_small_all_dirs (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [radius_attainment_perm_iff σ ((hyPolar x d).2.1 σ), (relIndex_ne_zero3 x d k).2]; simp
  have hFirstFamily := fun x => dyadic_pair_cases_of_two_indices hA hB' hC hD hL firstCost (two_small_all_dirs
      (C.S x)).1 (C.S x).alpha_grade_zero_projection (hq x) fun k => by
    rw [radius_attainment_perm_iff σ ((hL.2.1 K F D u s _ _ _ (two_small_all_dirs _).1 (C.S x).alpha_grade_zero_projection (hq x)).2.1 σ),
      (relIndex_ne_zero3 x (C.nonempty_dir s hB x).some k).1]; simp
  have hNormLeR := fun w => max_valuation_comp_perm w u σ
  have hPt := outgoing_edge_or_pair_order_bounds s.ne f hB C sub
  have mu := fun δ a => mem_bounded_products_of_mem4 one_pos (coord_mem_comparison_list D δ u (σ a))
  have normExponent := fun δ a b => mem_bounded_products_of_mem4 one_pos (log_deriv_ratio_mem_cone_generators2 (D := D) δ u (σ a) (σ b))
  have hMeetEq := fun δ a b c => weighted_log_deriv_mem_bounded_products (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => not_label_symmetry_of_common_max s.ne (C.S x0) (i := σ i)
  have hFixed7 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨one_le_I_one, three_le_two_pow_I_one⟩ := firstCost.log_deriv_ratio_sub_and_weighted_sum
  have v0 := firstCost.ne 0; have v1 := firstCost.ne 1; have v2 := firstCost.ne 2; have v3 := firstCost.ne 3
  have exists_analytic_extension : ¬ FirstTwoBelowLast (C.S x0).projectedUnitValuation v := fun o => nm 3 (fun d =>
    (FirstTwoBelowLast.last_two_eq_max firstCost ⟨DirectionalValuationSystem.direction_lt_of_base_lt9 _ d o.1,
        DirectionalValuationSystem.direction_lt_of_base_lt9 _ d o.2⟩).2.trans (hNormLeR _)) m
  obtain ⟨d0, real2⟩ : ∃ d, FirstTwoBelowLast ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((CoordinateFieldData x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (hNormLeR _)) m
  have ne : weightedLogDerivSeventhPower D v 0 1 3 ≠ 0 ∧ weightedLogDerivSeventhPower D v 1 3 3 ≠ 0 := by
    have := ((CoordinateFieldData x0 d0).1 real2).1
    rw [(hyPolar x0 d0).2.1] at this
    constructor <;> intro z <;> exact (hyPolar x0 d0).1 (by rw [← this, z]; simp)
  have hPair01_2 : logDeriv2 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [weightedLogDerivSeventhPower, z])
  have hRatioOneThreeNe : logDeriv2 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [weightedLogDerivSeventhPower, z])
  have hRatio03NeZero : logDeriv2 D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [weightedLogDerivSeventhPower,
      z] using (((CoordinateFieldData x0 d0).1 real2).2).symm)
  have hIdem4 : ∀ x d, FirstTwoBelowLast ((C.S x).w d) v → (C.S x).w d (-(v 0 * logDeriv2 D (v 0 / v 3) ^ 7) /
      (v 1 * logDeriv2 D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * logDeriv2 D (v 0 / v 3) ^ 7) / (v 1 * logDeriv2 D (v 1 / v 3) ^ 7) =
          -(weightedLogDerivSeventhPower D v 0 3 3 / weightedLogDerivSeventhPower D v 1 3 3) by
        unfold weightedLogDerivSeventhPower; field_simp, Valuation.map_neg, map_div₀, ((CoordinateFieldData x d).1 o).2,
            div_self (by simpa using ne.2)]
  have hPair23_3 : weightedLogDerivSeventhPower D v 2 3 1 ≠ 0 := by
    intro z
    have z : logDeriv2 D (v 2 / v 3) = 0 := by simpa [weightedLogDerivSeventhPower, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := hFixed7 0 1 fun c => hPair01_2 (by rw [logDeriv2]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : FirstTwoBelowLast ((C.S x).w d) v
    · have := hIdem4 x d o
      rw [show logDeriv2 D (v 0 / v 3) = -(v 1 * logDeriv2 D (v 1 / v 3)) /
          v 0 by field_simp; linear_combination three_le_two_pow_I_one - v 2 * z,
        show -(v 0 * (-(v 1 * logDeriv2 D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * logDeriv2 D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((CoordinateFieldData x d).2 o).1.trans ((CoordinateFieldData x d).2 o).2.1.symm)
  have z0 : ∀ w, selectedSeventhPowerTerm D w v ≠ 0 := fun w => by unfold selectedSeventhPowerTerm; split_ifs <;> simp [*]
  have dom : ∀ x d, size2 ((C.S x).w d (selectedSeventhPowerTerm D ((C.S x).w d) v)) =
      size2 ((C.S x).w d (selectedSeventhPowerTerm D (C.S x).projectedUnitValuation v)) ∧
      (C.S x).w d (selectedSeventhPowerTerm D (C.S x).projectedUnitValuation v) ≤ (C.S x).w d (selectedSeventhPowerTerm D
          ((C.S x).w d) v) ∧ (¬ FirstTwoBelowLast (C.S x).projectedUnitValuation v → FirstTwoBelowLast ((C.S x).w d) v →
      (C.S x).w d (selectedSeventhPowerTerm D (C.S x).projectedUnitValuation v) < (C.S x).w d (selectedSeventhPowerTerm D
          ((C.S x).w d) v)) := by
    intro x d
    by_cases o : FirstTwoBelowLast (C.S x).projectedUnitValuation v
    · have order2 : ∀ d, FirstTwoBelowLast ((C.S x).w d) v := fun d =>
        ⟨DirectionalValuationSystem.direction_lt_of_base_lt9 (C.S x) d o.1,
        DirectionalValuationSystem.direction_lt_of_base_lt9 (C.S x) d o.2⟩
      simp only [selectedSeventhPowerTerm, o, order2 d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r hrZeroCond hrZeroCond
      · exact ⟨rfl, le_rfl⟩
      · have coordWeight : ∀ w : Valuation F Γ, w (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 0 / v 3)) < 1 ↔
          w (logDeriv2 D (v 0 / v 1)) < w (logDeriv2 D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := valuation_one_sub_mul_sixth_pow_bounds (C.S x) d (fun d =>
            hIdem4 x d (order2 d)) ((coordWeight _).2 r) fun c => hrZeroCond ((coordWeight _).1 c)
        have e1 := hIdem4 x d (order2 d)
        generalize hη : logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * logDeriv2 D (v 0 / v 3) ^ 7) / (v 1 * logDeriv2 D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : logDeriv2 D (v 2 / v 3) = -(v 1 * logDeriv2 D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, one_le_I_one]; exact eq_neg_mul_div_of_linear_relation v1 v2 hRatio03NeZero
              hRatioOneThreeNe three_le_two_pow_I_one
        have id : (v 3 / v 1) ^ 2 * weightedLogDerivSeventhPower D v 2 3 1 =
            -((weightedLogDerivSeventhPower D v 1 3 3)⁻¹ * weightedLogDerivSeventhPower D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold weightedLogDerivSeventhPower; rw [h23, ← hη, ← he]; exact seventh_power_ratio_identity v0 v1
              v2 v3 hRatio03NeZero hRatioOneThreeNe hPair01_2
        have hEtaPos : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero hPair01_2 hRatio03NeZero))
        have hDimEtaSqZero : size2 ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, dim_one17]
        have one_le_y : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 hEtaPos)]; exact t1
        have hyPos : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le one_le_y).ne'
        have ly : size2 ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := dim_mul23 hyPos hEtaPos
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ hEtaPos], hDimEtaSqZero] at a
          have b := dim_le_of_le20 hEtaPos t1
          have c := dim_le_of_le20 ((zero_lt_iff.2 hEtaPos).trans_le t1).ne' t2
          rw [dim_one17] at c; linarith
        have k1_2 : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((order2 d).last_two_eq_max firstCost).1, div_self (by simpa)]; simp
        have k2 : (C.S x).w d ((v 3 / v 1) ^ 2 * weightedLogDerivSeventhPower D v 2 3 1) =
            (C.S x).w d ((weightedLogDerivSeventhPower D v 1 3 3)⁻¹ * weightedLogDerivSeventhPower D v 0 1 3 ^ 2) *
                (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, k1_2, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [k2]
        exact ⟨by rw [dim_mul23 (by simp [ne]) (pow_ne_zero _ hyPos), dim_pow hyPos, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ one_le_y)⟩
      · exact absurd (DirectionalValuationSystem.direction_lt_of_base_lt9 (C.S x) d hrZeroCond) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases order2 : FirstTwoBelowLast ((C.S x).w d) v
      swap
      · simp [selectedSeventhPowerTerm, o, order2]
      obtain ⟨hLeMul3, hLeU⟩ := order2.last_two_eq_max firstCost
      have hMul7 : (C.S x).projectedUnitValuation (v 3) = n746359 (C.S x).projectedUnitValuation v :=
          valuation_eq_max_iff.2 fun j => DirectionalValuationSystem.base_indicator_le_of_direction_le (C.S x) d
          (valuation_eq_max_iff.1 hLeU j)
      have two_mul_dist_le_of_geodesics : (C.S x).projectedUnitValuation (v 2) =
          n746359 (C.S x).projectedUnitValuation v := valuation_eq_max_iff.2 fun j =>
          DirectionalValuationSystem.base_indicator_le_of_direction_le (C.S x) d (valuation_eq_max_iff.1
          (hLeMul3.trans hLeU) j)
      obtain ⟨-, hWidthBound, r⟩ := (hFirstFamily x).2 o
      simp only [selectedSeventhPowerTerm, o, order2, DirectionalValuationSystem.direction_lt_of_base_lt9
          (C.S x) d (r two_mul_dist_le_of_geodesics hMul7), if_true, if_false]
      have lt : (C.S x).w d (weightedLogDerivSeventhPower D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 *
          weightedLogDerivSeventhPower D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 order2.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, hMul7.trans hWidthBound.symm, div_self (by simpa), one_pow, one_mul]
  have volume_le_with_scale_error : ∀ x d, order2 ((C.S x).w d (selectedSeventhPowerTerm D ((C.S x).w d) v)) ≤
      order2 ((C.S x).w d (selectedSeventhPowerTerm D (C.S x).projectedUnitValuation v)) := fun x d =>
    (((le_iff_dim_lt_or_eq_and_order_ge2 (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ order2 ((C.S x).w d (selectedSeventhPowerTerm D ((C.S x).w d) v))) →
      ∀ d, order2 ((C.S x).w d (selectedSeventhPowerTerm D (C.S x).projectedUnitValuation v)) = 0 :=
    fun x h => eq_zero_of_nonneg_of_finsum_nonpos ((C.S x).fin _) (fun a => (h a).trans (volume_le_with_scale_error x a))
        ((C.S x).sum _).le
  obtain ⟨Y, -, hYOrder, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (selectedSeventhPowerTerm D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ volume_le_with_scale_error x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ boundedLaurentProducts 1 (comparisonList D ((C.S e.1).δ e.2) u) →
          b ∈ boundedLaurentProducts 1 (comparisonList D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, valuation_le_iff_of_agree (fun g hg => (t g (sub _ _ hg)).2.2)
            (mem_bounded_products_mono (by norm_num) hb)
          (mem_bounded_products_mono (by norm_num) ha)]
      have z : selectedSeventhPowerTerm D ((C.S e'.1).w e'.2) v = selectedSeventhPowerTerm D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (normExponent _ 0 1) (normExponent _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.dim_sub_order_of_edge he (sub _ _ ?_) n
      unfold selectedSeventhPowerTerm
      split_ifs
      · exact mem_bounded_products_mono (by norm_num) (bounded_products_mul (pow_ne_zero 2 (div_ne_zero v3 v1))
          (bounded_products_pow 2 (div_mem_bounded_products one_pos
          (coord_mem_comparison_list D _ u (σ 3)) (coord_mem_comparison_list D _ u (σ 1)) v1)) (hMeetEq _ 2 3 1))
      · exact mem_bounded_products_mono (by norm_num) (bounded_products_mul (inv_ne_zero ne.2)
          (bounded_products_inv (hMeetEq _ 1 3 3)) (bounded_products_pow 2 (hMeetEq _ 0 1 3)))
      · exact mem_bounded_products_mono (by norm_num) (hMeetEq _ 2 3 1))
    (fun ⟨x, d⟩ => (hPt ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : FirstTwoBelowLast ((C.S x).w d) v
      swap
      · rw [selectedSeventhPowerTerm, if_neg o]; exact (h2 _ _ _ (((CoordinateFieldData x d).2 o).2.1.trans (hNormLeR _)) hPair23_3).1
      have sampleDegrees := (o.last_two_eq_max firstCost).2.trans (hNormLeR _)
      have a := congrArg order2 ((CoordinateFieldData x d).1 o).1
      rw [(hyPolar x d).2.1, show order2 (pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d,
          valuation_order_pow16 (by simp [ne]),
        valuation_order_mul29 (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ order2 ((C.S x).w d (weightedLogDerivSeventhPower D v 0 1 3)) ∧
          _ ≤ order2 ((C.S x).w d (weightedLogDerivSeventhPower D v 0 1 3)) := h2 _ _ _ sampleDegrees ne.1
      have c : 0 ≤ order2 ((C.S x).w d (weightedLogDerivSeventhPower D v 1 3 3)) := (h2 _ _ _ sampleDegrees ne.2).1
      rw [selectedSeventhPowerTerm, if_pos o]
      split_ifs with r
      · have e1 := hIdem4 x d o
        have : (C.S x).w d (logDeriv2 D (v 1 / v 3)) = (C.S x).w d (logDeriv2 D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← one_le_I_one])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, hRatioOneThreeNe]), Valuation.map_neg, map_mul, map_mul,
            map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [hRatio03NeZero]) e1
        have hFirstBound4 : weightedLogDerivSeventhPower D v 2 3 3 ≠ 0 := by simpa [weightedLogDerivSeventhPower,
            v1, v2, v3] using hPair23_3
        have g : 0 ≤ order2 ((C.S x).w d (weightedLogDerivSeventhPower D v 2 3 3)) := (h2 _ _ _ sampleDegrees hFirstBound4).1
        have k := h1 (σ 1)
        simp only [normalizedCoordOrder, e2, ← sampleDegrees] at b k
        rw [show (v 3 / v 1) ^ 2 * weightedLogDerivSeventhPower D v 2 3 1 = (v 3 / v 1) ^ 4 *
            weightedLogDerivSeventhPower D v 2 3 3 by unfold weightedLogDerivSeventhPower; field_simp, map_mul,
          valuation_order_mul29 (by simp [v1, v3]) (by simpa), map_pow, valuation_order_pow16 (by simp [v1,
              v3]), valuation_order_div3 v3 v1]
        change order2 ((C.S x).w d (v 1)) - order2 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ order2 ((C.S x).w d (v 1)) -
            order2 ((C.S x).w d (v 3)) at k
        change _ ∧ order2 ((C.S x).w d (v 1)) - order2 ((C.S x).w d (v 3)) + (order2 ((C.S x).w d (v 1)) -
            order2 ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, valuation_order_div3 (pow_ne_zero _ ne.1) ne.2, map_pow, valuation_order_pow16 (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg order2 (hY ⟨x0, d⟩)).trans hYOrder
  have := (((lt_iff_dim_lt_or_eq_and_order_gt (by simp [z0]) (by simp [z0])).1
      ((dom x0 d0).2.2 exists_analytic_extension real2)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end ArithmeticCore.DiophantineExamples
