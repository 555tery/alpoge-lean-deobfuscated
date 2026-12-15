/- Reading edition
Combines height comparisons, common zero bounds for exceptional and rational function
fibres, and a line counting estimate to bound rational points admitting cubic
presentations.
-/

module
public import P.Consequences.P.PositiveGenusPointCountingFramework
public import P.Consequences.E.EllipticCaseCountReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.IntegralPointCounting.QuotientClosure

open NumberField Height Real Module Polynomial ArithmeticCore.V.Vojta ArithmeticCore.ReciprocalDifferenceHeights ArithmeticResults.Curves2

namespace PlaneDataCountingBound

def fractionValue {k : Type} [Field k] (A : k[X][X]) (B : k[X]) (z : ℚ × ℚ) : k :=
  A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)

variable {F : Type} [Field F] [NumberField F]

theorem logHeight_ratCast_le (q : ℚ) : logHeight₁ (q : F) ≤ 2 * finrank ℚ F * logHeight₁ q := by
  have hR : (1 : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by exact_mod_cast le_max_of_le_right q.den_pos
  have hnum : logHeight₁ (q.num : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine ArithmeticCore.Heights6.CubicCrossRatioHeightBound.logHeight_intCast_le3 q.num hR ?_
    have h1 : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast le_max_left _ _
  have hden : logHeight₁ (q.den : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine (ArithmeticCore.Heights6.CubicCrossRatioHeightBound.logHeight_natCast_le5 (F := F) q.den).trans ?_
    gcongr
    exact_mod_cast le_max_right _ _
  rw [Rat.cast_def, div_eq_mul_inv, Rat.logHeight₁_eq_log_max]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  linarith

theorem fractionBounds_mono_height {d n : ℕ} {J J' : ℝ} {A : F[X][X]} {B : F[X]}
    (h : FractionBounds (fun c : F => logHeight₁ c ≤ J) d n A B) (hIndexJ : J ≤ J') :
    FractionBounds (fun c : F => logHeight₁ c ≤ J') d n A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j => (h.2.2.2.2.1 i j).trans hIndexJ, fun j => (h.2.2.2.2.2 j).trans hIndexJ⟩

variable {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)}

open scoped Classical in
theorem card_zero_locus_le_of_lower_degree {k : Type} [Field k] [CharZero k] (common : CommonZeroBound) (hP : P.Monic)
    (hirr : Irreducible P) (hIndexWeightEq : DegreeLe2 P n) (hT : PlanePointsInBox P J T) {H : k[X][X]} (hH : H ≠ 0)
    (hlt : H.natDegree < P.natDegree) (hc : ∀ i, (H.coeff i).natDegree ≤ n) :
    (T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0).card ≤ 16 * n ^ 3 := by
  have h := common k n P H hP hirr hIndexWeightEq hH hlt hc
  have hsub : ((T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0 : Finset _) : Set (ℚ × ℚ)) ⊆
      {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0} := by
    intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hT z hz.1).2.2, hz.2⟩
  have := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

theorem card_vertical_line_le (common : CommonZeroBound) (hP : P.Monic) (hirr : Irreducible P) (hIndexWeightEq : DegreeLe2 P n)
    (hT : PlanePointsInBox P J T) (hpos : 0 < P.natDegree) (c : ℚ) :
    (T.filter fun z => z.1 = c).card ≤ 16 * n ^ 3 := by
  have hn : 1 ≤ n := hpos.trans_le hIndexWeightEq.1
  refine le_trans (Finset.card_le_card ?_) (card_zero_locus_le_of_lower_degree (k := ℚ) common hP hirr hIndexWeightEq hT
    (H := C (X - C c)) (C_ne_zero.mpr (X_sub_C_ne_zero _)) (by rw [natDegree_C]; exact hpos) ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalEval_C]
    simp [hz.2]
  · intro i
    rw [coeff_C]
    split_ifs
    · rw [natDegree_X_sub_C]; exact hn
    · simp

open scoped Classical in
theorem card_fiber_value_le (common : CommonZeroBound) (hP : P.Monic) (hirr : Irreducible P) (hIndexWeightEq : DegreeLe2 P n)
    (hT : PlanePointsInBox P J T) {S : F → Prop} {A : F[X][X]} {B : F[X]} (hAB : FractionBounds S P.natDegree n A B)
    (hnc : ∀ c, A ≠ C (C c * B)) {s : Finset (ℚ × ℚ)} (hs : s ⊆ T)
    (hB : ∀ z ∈ s, B.eval (z.1 : F) ≠ 0) (c : F) :
    (s.filter fun z => fractionValue A B z = c).card ≤ 16 * n ^ 3 := by
  obtain ⟨hAConditions, hCeilBound3, -, hBAux, -, -⟩ := hAB
  refine le_trans (Finset.card_le_card ?_) (card_zero_locus_le_of_lower_degree common hP hirr hIndexWeightEq hT
    (H := A - C (C c * B)) (sub_ne_zero.mpr (hnc c)) ?_ ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hs hz.1, ?_⟩
    have h := hz.2
    rw [fractionValue, div_eq_iff (hB z hz.1)] at h
    rw [evalEval_sub, evalEval_C, h]
    simp
  · refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C]
    exact max_lt hAConditions (by omega)
  · intro i
    rw [coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (hCeilBound3 i) ?_)
    split_ifs
    · exact (natDegree_C_mul_le c B).trans hBAux
    · simp

end PlaneDataCountingBound

open PlaneDataCountingBound in
theorem cubic_point_bound_of_line (common : CommonZeroBound) (meet : NewPrimeLogBound) (G G' : ℕ → ℕ) (hG : Lift G G')
    (line : PrimeSupportCountingBound G) : PlaneDataCountingBound G' := by
  classical
  intro n J P T F _ _ hIndexJ hP hirr hIndexWeightEq hT hF hD
  obtain ⟨A, A', B, e, E, hA, -, hnc, he, hEraseSumLe, hE, hTE⟩ := hD
  have hpos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hA.1
  have hfin : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF.1
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hLogTwo : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hRankLogLe : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    simpa using mul_le_mul hfin hLogTwo (log_nonneg (by norm_num)) hn
  have hq : ∀ q : ℚ, logHeight₁ q ≤ J → logHeight₁ (q : F) ≤ n * (2 * J) := fun q hq' => by
    have h := logHeight_ratCast_le (F := F) q
    nlinarith [mul_le_mul hfin hq' (zero_le_logHeight₁ q) hn]
  have hdNonneg : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  have hHeightSub : ∀ x a, logHeight₁ (x - e a) ≤ n + logHeight₁ x + J := fun x a => by
    have := logHeight₁_sub_le x (e a)
    rw [totalWeight_eq_finrank] at this
    linarith [hEraseSumLe a]
  have hHeightDiv : ∀ x y : F, logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := fun x y => by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 20 * ((n : ℝ) + 1) ^ 4 * J := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = 20 * (n + 1) ^ 5 := ⟨_, rfl⟩
  have hA7 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have hCtl : (n : ℝ) + J ≤ ((n : ℝ) + 1) ^ 4 * J := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hJLe : J ≤ ((n : ℝ) + 1) ^ 4 * J := le_mul_of_one_le_left hJNonneg hA7
  have hφ : ∀ z ∈ T, logHeight₁ ((fractionValue A B z - e 0) / (e 1 - e 0)) ≤ J' := by
    intro z hz
    have hu : logHeight₁ (fractionValue A B z) ≤ 8 * ((n : ℝ) + 1) ^ 4 * (2 * J) :=
      EllipticCaseCount.logHeight_ratio_le (fractionBounds_mono_height hA (J' := 2 * J) (by linarith)) hIndexWeightEq.1 hfin
        (by linarith) (hq _ (hT z hz).1) (hq _ (hT z hz).2.1)
    have h1 := hHeightSub (fractionValue A B z) 0
    have h2 := hHeightSub (e 1) 0
    have h3 := hHeightDiv (fractionValue A B z - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [hEraseSumLe 1]
  have hLamBound : logHeight₁ ((e 2 - e 0) / (e 1 - e 0)) ≤ J' := by
    have h1 := hHeightSub (e 2) 0
    have h2 := hHeightSub (e 1) 0
    have h3 := hHeightDiv (e 2 - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [hEraseSumLe 1, hEraseSumLe 2]
  obtain ⟨T₁, hT₁⟩ : ∃ s, s = T.filter fun z => z.1 ∉ E := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ s, s = T₁.filter fun z => ∏ a, (fractionValue A B z - e a) ≠ 0 := ⟨_, rfl⟩
  have hm₁ : ∀ z, z ∈ T₁ ↔ z ∈ T ∧ z.1 ∉ E := fun z => by rw [hT₁, Finset.mem_filter]
  have hm₂ : ∀ z, z ∈ T₂ ↔ z ∈ T₁ ∧ ∏ a, (fractionValue A B z - e a) ≠ 0 := fun z => by rw [hT₂, Finset.mem_filter]
  have hsq : ∀ z ∈ T₁, fractionValue A' B z ^ 2 = ∏ a, (fractionValue A B z - e a) := fun z hz =>
    (hTE z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).2
  have hB₁ : ∀ z ∈ T₁, B.eval (z.1 : F) ≠ 0 := fun z hz => (hTE z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).1
  have hRoot5 : ∀ z ∈ T₂, rootDifferenceProduct4 ![1, (e 2 - e 0) / (e 1 - e 0)] ((fractionValue A B z - e 0) / (e 1 - e 0)) =
      fractionValue A' B z ^ 2 / (e 1 - e 0) ^ 3 := fun z hz => by
    rw [EllipticCaseCount.cubic_normalize_eq e hdNonneg, hsq z ((hm₂ z).1 hz).1]
  have hWitness : ∀ z ∈ T₂, fractionValue A' B z ≠ 0 := fun z hz h0 => by
    apply ((hm₂ z).1 hz).2
    rw [← hsq z ((hm₂ z).1 hz).1, h0]
    simp
  have hrn : ∀ z ∈ T₂, rootDifferenceProduct4 ![1, (e 2 - e 0) / (e 1 - e 0)] ((fractionValue A B z - e 0) / (e 1 - e 0)) ≠ 0 :=
    fun z hz => by rw [hRoot5 z hz]; exact div_ne_zero (pow_ne_zero _ (hWitness z hz)) (pow_ne_zero _ hdNonneg)
  have hnn' : n + 1 ≤ n' := by
    have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hCoordNondeg : ((T₂.image fun z => (fractionValue A B z - e 0) / (e 1 - e 0)).card : ℝ) ≤ G n' * exp (J' / (n' + 1)) := by
    refine line 1 n' J' F ![1, (e 2 - e 0) / (e 1 - e 0)] (fun _ => 0) _ (by omega) ⟨hF.1.trans (by omega), ?_⟩
      ?_ (EllipticCaseCount.admissible_of_injective e he) ?_ ?_ ?_
    · rw [hJ']; linarith [hF.2]
    · rw [hJ']; nlinarith
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logHeight₁_one]
        rw [hJ']; positivity
      · simpa using hLamBound
    · intro _
      rw [logHeight₁_zero, hJ']
      positivity
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hrn z hz, hφ z ((hm₁ z).1 ((hm₂ z).1 hz).1).1, fun x₀ hx₀ => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx₀
      have hm := meet F 2 1 _ _ _ (fractionValue A' B z / fractionValue A' B w) (EllipticCaseCount.admissible_of_injective e he) (hrn z hz)
        (hrn w hw) (by rw [hRoot5 z hz, hRoot5 w hw]; field_simp [hWitness w hw, hdNonneg])
      norm_num [Nat.choose] at hm
      refine (ArithmeticCore.ReciprocalDifferenceHeights.HeightBoundFromPrimeEstimates.prime_log_sum_mono
        ((ArithmeticCore.ReciprocalDifferenceHeights.HeightBoundFromPrimeEstimates.finite_difference_support ArithmeticCore.ProjectiveVanishingOrders.finite_vanishing_order_support _ (hrn z hz)).subset
          Set.sdiff_subset) (Set.sdiff_subset_sdiff_right Set.subset_union_left)).trans ?_
      have : (n : ℝ) ≤ n' := by exact_mod_cast (Nat.le_succ n).trans hnn'
      linarith
  have hExp : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    rw [exp_le_exp, hJ', hn', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hc1 : (T.filter fun z => z.1 ∈ E).card ≤ 16 * n ^ 3 * n := by
    refine (Finset.card_le_mul_card_image (f := fun z : ℚ × ℚ => z.1) _ (16 * n ^ 3)
      fun c _ => ?_).trans ?_
    · refine le_trans (Finset.card_le_card ?_) (card_vertical_line_le common hP hirr hIndexWeightEq hT hpos c)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    · gcongr
      refine (Finset.card_le_card ?_).trans hE
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hz).2
  have hcBound3 : (T₁.filter fun z => ¬∏ a, (fractionValue A B z - e a) ≠ 0).card ≤ 16 * n ^ 3 * 3 := by
    refine (Finset.card_le_mul_card_image (f := fun z => fractionValue A B z) _ (16 * n ^ 3) fun c _ => ?_).trans ?_
    · refine card_fiber_value_le common hP hirr hIndexWeightEq hT hA hnc ?_ ?_ c
      · intro z hz
        exact ((hm₁ z).1 (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact hB₁ z (Finset.mem_filter.mp hz).1
    · gcongr
      refine (Finset.card_le_card (t := Finset.univ.image e) ?_).trans (Finset.card_image_le.trans (by simp))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp (not_not.mp h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (sub_eq_zero.mp ha).symm⟩
  have hc3 : T₂.card ≤ 16 * n ^ 3 * (T₂.image fun z => (fractionValue A B z - e 0) / (e 1 - e 0)).card := by
    refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine le_trans (Finset.card_le_card ?_) (card_fiber_value_le common hP hirr hIndexWeightEq hT hA hnc
      (s := T₁) (fun z hz => ((hm₁ z).1 hz).1) hB₁ (fractionValue A B w))
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨((hm₂ z).1 hz.1).1, ?_⟩
    have h := hz.2
    rwa [div_left_inj' hdNonneg, sub_left_inj] at h
  have hs1 : (T.filter fun z => z.1 ∈ E).card + T₁.card = T.card := by
    rw [hT₁]; exact Finset.card_filter_add_card_filter_not _
  have hSqrtLe4 : (T₁.filter fun z => ¬∏ a, (fractionValue A B z - e a) ≠ 0).card + T₂.card = T₁.card := by
    rw [hT₂, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hN : (T.card : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
      16 * n ^ 3 * (T₂.image fun z => (fractionValue A B z - e 0) / (e 1 - e 0)).card := by
    have : T.card ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
        16 * n ^ 3 * (T₂.image fun z => (fractionValue A B z - e 0) / (e 1 - e 0)).card := by linarith
    exact_mod_cast this
  have hGStep : ((16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) : ℕ) : ℝ) ≤ G' n := by
    exact_mod_cast EllipticCaseCount.growth_cubic_le_lift hG n
  push_cast at hGStep
  rw [hn'] at hCoordNondeg
  have hEBound : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hX := hCoordNondeg.trans (mul_le_mul_of_nonneg_left (hn' ▸ hExp) (Nat.cast_nonneg _))
  have hc : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right hGStep (exp_pos (J / (n + 1))).le,
    mul_le_mul_of_nonneg_left hEBound (by positivity : (0 : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3)]

end ArithmeticResults.IntegralPointCounting.QuotientClosure
