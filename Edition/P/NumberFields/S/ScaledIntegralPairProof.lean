/- Reading edition
Proves the scaled integral pair statement by placing elements of fractional ideals with
prescribed archimedean sizes and controlling denominators via products of truncated
absolute values.
-/

import P.NumberFields.P.PeriodBoundStatementInterfaces
import P.Arithmetic.F.FractionalIdealsWithPrescribedValuations

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.UltraproductHeights ArithmeticCore.UltraproductHeights.FractionalIdealValuations
open scoped nonZeroDivisors

namespace scaledPairOfPlacement

variable {F : Type} {ζ : Type} [Fintype ζ]

def symmetricTowerExcess (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem one_le_prod_max_one (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem one_le_symmetricTowerExcess (f : F → ℝ) (z : ζ → F) : 1 ≤ symmetricTowerExcess f z := one_le_prod_max_one _ f z

theorem symmetricTowerExcess_pos (f : F → ℝ) (z : ζ → F) : 0 < symmetricTowerExcess f z := one_pos.trans_le (one_le_symmetricTowerExcess f z)

theorem le_symmetricTowerExcess (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ symmetricTowerExcess f z := by
  classical
  rw [symmetricTowerExcess, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (one_le_prod_max_one _ f z)

theorem symmetricTowerExcess_eq_one {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : symmetricTowerExcess f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem log_symmetricTowerExcess_eq_sum (f : F → ℝ) (z : ζ → F) : Real.log (symmetricTowerExcess f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem posLog_eq_log_max_one2 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def sumDenominatorExponents (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem pow_toNat_eq_max_one {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem residueNorm_pow_stageExponent (z : ζ → F) (v : FinitePlace F) :
    residueNorm v ^ sumDenominatorExponents z v = symmetricTowerExcess v z := by
  rw [sumDenominatorExponents, ← Finset.prod_pow_eq_pow_sum, symmetricTowerExcess]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [pow_toNat_eq_max_one (PrescribedValuationIdeal.one_lt_residueNorm v), ← PrescribedValuationIdeal.apply_eq_residue_norm_pow_neg_count v hz]

theorem stageExponent_eq_zero {z : ζ → F} {v : FinitePlace F} (h : symmetricTowerExcess v z = 1) :
    sumDenominatorExponents z v = 0 := by
  by_contra hNonzero
  have := one_lt_pow₀ (PrescribedValuationIdeal.one_lt_residueNorm v) hNonzero
  rw [residueNorm_pow_stageExponent, h] at this
  exact lt_irrefl _ this

theorem exists_finset_forall_place_le_one (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v hWitness => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at hWitness
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v hWitness => ne_of_gt hWitness
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v hWitness i => ?_⟩
  by_contra h
  exact hWitness ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem exists_modulus_for_places {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [PrescribedValuationIdeal.mem_iff_count_le one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have hWitness := h (FinitePlace.mk v)
    rw [PrescribedValuationIdeal.apply_eq_residue_norm_pow_neg_count _ hx, FinitePlace.maximalIdeal_mk] at hWitness
    by_contra hlt
    have := one_lt_zpow₀ (PrescribedValuationIdeal.one_lt_residueNorm (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem house_le_of_places {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logHouse_le_of_places {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    logHouse x ≤ ν := by
  rw [logHouse, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (house_le_of_places (Real.exp_pos ν).le h))

theorem exists_scaled_pair_of_ideal {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * symmetricTowerExcess v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * symmetricTowerExcess w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ logHouse n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        logHouse (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (one_le_symmetricTowerExcess v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := exists_modulus_for_places hfin
  have hFiniteLeOne : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (le_symmetricTowerExcess v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => exists_modulus_for_places (hFiniteLeOne i)
  refine ⟨n, m, ?_, hn, logHouse_le_of_places hν fun w => ?_, fun i => ⟨by rw [hm, hn], logHouse_le_of_places hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (one_le_symmetricTowerExcess w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_symmetricTowerExcess w z i) (by positivity)).trans (hw w)

theorem exists_mem_fractional_ideal_place_bounds (hB : fractionalIdealPlaceBounds) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      idealApproximationConstant F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * idealApproximationConstant F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem ne_zero_of_place_lower_bound {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem sum_mult_sub_log (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (symmetricTowerExcess w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (symmetricTowerExcess w z) := by
  have hSumMultEqFinrank : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← hSumMultEqFinrank, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem mul_excess_le_exp {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (symmetricTowerExcess w z))) (hc : c ≤ ν - Real.log M) : x * symmetricTowerExcess w z ≤
        Real.exp ν := by
  have he := symmetricTowerExcess_pos w z
  calc x * symmetricTowerExcess w z ≤ M * Real.exp (c - Real.log (symmetricTowerExcess w z)) * symmetricTowerExcess w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem log_root_discriminant_nonneg : 0 ≤ logRootDiscriminant F := by
  rw [logRootDiscriminant]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem log_six_le_two : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem ideal_approximation_constant_pos3 : 0 < idealApproximationConstant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [idealApproximationConstant]
  positivity

theorem log_three_mul_constant_le : Real.log (3 * idealApproximationConstant F) ≤ 2 * fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := log_root_discriminant_nonneg (F := F)
  have hdNonneg : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * idealApproximationConstant F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + logRootDiscriminant F := by
    rw [idealApproximationConstant, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 hdNonneg),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, fieldConstant2]
  nlinarith [log_six_le_two, mul_nonneg hl hr]

end scaledPairOfPlacement

open scaledPairOfPlacement in
theorem scaled_pair_holds : scaledPairOfPlacement := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := exists_finset_forall_place_le_one z
  have hOutsideT : ∀ v ∉ T, symmetricTowerExcess (⇑v) z = 1 := fun v hWitness => symmetricTowerExcess_eq_one (hT v hWitness)
  have hsupp : (Function.support fun v : FinitePlace F => (sumDenominatorExponents z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v hWitness => ?_
    by_contra h
    exact hWitness (by simp [stageExponent_eq_zero (hOutsideT v h)])
  obtain ⟨I, hISpec, hProdExp⟩ := exists_prescribed_valuation_ideal F (fun v => (sumDenominatorExponents z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * symmetricTowerExcess v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ residueNorm v ^ (-(sumDenominatorExponents z v : ℤ)) := (hISpec a).1 ha v
    rw [zpow_neg, zpow_natCast, residueNorm_pow_stageExponent] at h
    calc v a * symmetricTowerExcess v z ≤ (symmetricTowerExcess v z)⁻¹ * symmetricTowerExcess v z :=
          mul_le_mul_of_nonneg_right h (symmetricTowerExcess_pos _ _).le
      _ = 1 := inv_mul_cancel₀ (symmetricTowerExcess_pos _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have hAPos : 0 < A := by rw [hA, hProdExp]; exact Real.exp_pos _
  have hLogA : Real.log A = ∑ v ∈ T, Real.log (symmetricTowerExcess v z) := by
    rw [hA, hProdExp, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, residueNorm_pow_stageExponent]
    · intro v hWitness
      by_contra h
      exact hWitness (by simp [stageExponent_eq_zero (hOutsideT v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (symmetricTowerExcess w z) :=
      ⟨_, rfl⟩
  have hHeightSum : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [hLogA, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => posLog_eq_log_max_one2 (by positivity)
      · intro v hWitness
        by_contra h
        exact hWitness (by
          show (v (z i)).posLog = 0
          rw [posLog_eq_log_max_one2 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [posLog_eq_log_max_one2 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, log_symmetricTowerExcess_eq_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < idealApproximationConstant F := ideal_approximation_constant_pos3
  have h3μ : 0 < 3 * idealApproximationConstant F := by positivity
  have hcov := log_three_mul_constant_le (F := F)
  have hSumLe : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * idealApproximationConstant F)) := by
    rw [← hHeightSum]
    have hsum : ∑ i, StatementData.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [StatementData.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * idealApproximationConstant F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have hNuNonneg : 0 ≤ ν := by
    have hfe : 0 ≤ fieldConstant2 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [fieldConstant2]
      linarith [log_root_discriminant_nonneg (F := F)]
    have hHtSumNonneg : 0 ≤ ∑ i, StatementData.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have hCZeroLe : c₀ ≤ ν - Real.log (3 * idealApproximationConstant F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have hWeightedSum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (symmetricTowerExcess w z)) = Real.log A := by
    rw [sum_mult_sub_log, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, hUZeroMem, hUZeroBounds⟩ := exists_mem_fractional_ideal_place_bounds hB I (fun w => c₀ - Real.log (symmetricTowerExcess w z))
    (by rw [← hA, hWeightedSum, Real.exp_log hAPos])
  have hUZeroNeZero : u₀ ≠ 0 := ne_zero_of_place_lower_bound (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hUZeroBounds w).1
  obtain ⟨n₀, m₀, hUZeroFactor, hn₀, hl₀, hm₀⟩ := exists_scaled_pair_of_ideal hmem hUZeroMem hUZeroNeZero hNuNonneg fun w =>
    mul_excess_le_exp h3μ (hUZeroBounds w).2 hCZeroLe
  obtain ⟨u₁, hUOneMem, hu₁⟩ := exists_mem_fractional_ideal_place_bounds hB I
      (fun w => ν - Real.log (3 * idealApproximationConstant F) - Real.log (symmetricTowerExcess w z))
    (by
      rw [← hA, sum_mult_sub_log, ← hP, ← Real.exp_log hAPos]
      exact Real.exp_le_exp.2 (by linarith))
  have hUOneNeZero : u₁ ≠ 0 := ne_zero_of_place_lower_bound (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, hUOneFactor, hn₁, hl₁, hm₁⟩ := exists_scaled_pair_of_ideal hmem hUOneMem hUOneNeZero hNuNonneg fun w =>
    mul_excess_le_exp h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨hUZeroFactor, hl₀, hm₀⟩
    · exact ⟨hUOneFactor, hl₁, hm₁⟩
  · intro v hWitness
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [symmetricTowerExcess_eq_one hWitness, Real.log_one, sub_zero] at h
    have hpos : 0 < idealApproximationConstant F * Real.exp (ν - Real.log (3 * idealApproximationConstant F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have hlog := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at hlog
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        log_six_le_two
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr hUZeroNeZero
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport hUZeroNeZero).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v hWitness; simp [hWitness]
    have hTU : T ⊆ U := by rw [hU]; intro v hWitness; simp [hWitness]
    have hProdBound : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one hUZeroNeZero
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v hWitness => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hWitness)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr hUZeroNeZero).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hUZeroNeZero).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have hLogASum : ∑ v ∈ U, Real.log (symmetricTowerExcess v z) = Real.log A := by
      rw [hLogA]
      refine (Finset.sum_subset hTU fun v _ hWitness => ?_).symm
      rw [hOutsideT v hWitness, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * idealApproximationConstant F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * idealApproximationConstant F) + c₀) - Real.log (symmetricTowerExcess w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (hUZeroBounds w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr hUZeroNeZero) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * idealApproximationConstant F) + Real.log A := by
            rw [sum_mult_sub_log, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * symmetricTowerExcess v z) := by
          refine Finset.sum_congr rfl fun v hWitness => ?_
          rw [symmetricTowerExcess_eq_one (hS v hWitness), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * symmetricTowerExcess v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (symmetricTowerExcess_pos _ _)).le
              (hmem u₀ hUZeroMem v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (symmetricTowerExcess v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (symmetricTowerExcess_pos _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * fieldConstant2 F) := by
          rw [hProdBound, hLogASum, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end ArithmeticCore.NumberFields.Constants2
