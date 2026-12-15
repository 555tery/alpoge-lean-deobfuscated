/- Reading edition
Duplicate edition collecting norm bounds for integer step data, logarithmic bounds for
shifted integers, prime factor splitting, and the assembly of the negative shift estimate.
-/

import P.NumberFields.A.AdaptedEvaluationBoundDefinitions
import P.NumberFields.D.DegreeAsIntegerStepWeightSum
import P.NumberFields.G.GenericFiberFiniteIntegerStepsPart3
import P.Auxiliary.D.DisjointPrimeFactorsWithBoundedRemainders
import P.Auxiliary.G.GridConvolutionPrimeCorrection

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace NegativeShiftEstimate
variable {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem coordinate_at_nat_point (C : A.SaturatedFiltration k R H N z) (u : ℕ) (v : Fin k) :
    TowerAuxiliary.supportLinearForm C.E v ((u : ℤ), 1) = u - N v := by
  simp [TowerAuxiliary.supportLinearForm, C.mappedLift v, ClassWordReduction.branchSpace, sub_eq_add_neg]

theorem norm_le_of_boundedBy {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) : norm2 y ≤ R :=
  (grid_bounded_one_iff_integer_step.2 hy).bounded2.norm_le_of_boundedBy R.cast_nonneg A.mass2.le

theorem norm_truncation_le {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) : norm2 y.center2 ≤ R :=
  (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass2 y).trans (norm_le_of_boundedBy hy)

theorem abs_degree_le {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) : |y.mean2| ≤ R :=
  (Filtration2.abs_firstMoment_le_norm_of_mass_one (L := A.M.Sub Unit) A.mass2 y).trans (norm_le_of_boundedBy hy)

theorem log_mul_pairing_le_norm_mul (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.bracket2 ℓ).b y ((A.bracket2 ℓ).nu2 ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (norm2 x.center2 * norm2 y.center2) := by
  have h := (A.bracket2 ℓ).abs_busemann_le y ((A.bracket2 ℓ).nu2 ((m : ℝ≥0) • x))
  rw [IndexSet.dist_center_origin, Filtration2.truncation_smul, normOf_smul, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.bracket2 ℓ).b y ((A.bracket2 ℓ).nu2 ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (norm2 y.center2 * (m * norm2 x.center2)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (norm2 x.center2 * norm2 y.center2) := by ring

theorem centered_norm_sq_lower_estimate2 {E : A.B.IntegralSupportData k} {q : A.F × A.F} (hp : E.IsAdapted q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm2 (E.eval2 q).center2 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm2 (E.eval2 q) ^ 2 - E.degree2 ^ 2) +
      (E.degree2 + (E.eval2 q).mean2) * ∑ v, (E.R v - (E.z v).mean2) * ln v := by
  have degree2 : (E.degree2 : ℝ) = k * R := by simp [LocalModels.Data2.degree2, hR]
  have hCover18 : LocalModels.IsIntegerStep (E.eval2 q) E.degree2 := E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1
  have hGenericFiberSum : (E.eval2 q).mean2 = ∑ v, (E.z v).mean2 := E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_degree_eq_sum hp.1
  have inner : t * (E.degree2 - (E.eval2 q).mean2) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mean2) * ln v := by
    rw [hGenericFiberSum, LocalModels.Data2.degree2, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (abs_degree_le (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (abs_degree_le hCover18)
  have hMulInner := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Filtration2.normOf_truncation_sq (show mass2 (A.M.Sub Unit) = 1 from A.mass2)]
  rw [degree2] at hMulInner range ⊢
  linarith

theorem exists_disjoint_primes_for_integer_shifts (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IntegralEvaluation.exists_disjoint_prime_factor_split hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨primeWitness, mem, hPrimeWitnessSpec⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← IntegralEvaluation.factor_log_sum_eq all, Finset.sum_union primeWitness]
  linarith

theorem log_abs_sub_le_of_neg {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (hAbsLe10 : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 hAbsLe10).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem log_le_log_abs_sub_of_neg {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem height_nat_point_eq_log {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end NegativeShiftEstimate

open NegativeShiftEstimate in
theorem negative_shift_estimate_holds (hTowerIneq : TowerAuxiliary.AdaptedEvalTowerInequality) (hSections : TowerAuxiliary.SectionDegreeLowerBound) : PositiveEvaluationDegreeBound := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.CoordPolynomial) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.CoordPolynomial => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have hCastPairEq : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.CoordPolynomial) : A.F), 1) := by simp [p]
  have hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F)) := hCastPairEq ▸ GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.agreeOff C hs
  have hGenericFiberEq : C.eval2 u = E.eval2 ((p.1 : A.F), (p.2 : A.F)) := by rw [hCastPairEq]; rfl
  have hTotalRadiusEq : (E.degree2 : ℝ) = k * R := by simp [E, LocalModels.Data2.degree2, C.range]
  have hCover18 : LocalModels.IsIntegerStep (E.eval2 ((p.1 : A.F), (p.2 : A.F))) E.degree2 := E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.D_nonneg (C.component2 v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have hEvalErrorNonneg : 0 ≤ evaluationError 2000 k R H := by unfold evaluationError; positivity
  have hEvalErrorLeScaled : evaluationError 2000 k R H ≤ (k + 1) * evaluationError 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hEvalErrorNonneg]
  have hny := norm_truncation_le hCover18
  have hGenericFiberEstimate := normOf_nonneg (E.eval2 ((p.1 : A.F), (p.2 : A.F))).center2
  rw [hGenericFiberEq]
  rcases Nat.eq_zero_or_pos E.degree2 with h0 | hR1
  · have hD := TowerAuxiliary.degree_eq_neg_sum_index_weight A _ E.degree2 (hGenericFiberEq ▸ GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.fin C hs) hCover18
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : norm2 (E.eval2 ((p.1 : A.F), (p.2 : A.F))).center2 = 0 := le_antisymm hny hGenericFiberEstimate
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.degree2 = 0 := by simp [E, LocalModels.Data2.degree2, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← hTotalRadiusEq]; exact_mod_cast hR1
  have hnz : ∀ v, norm2 (E.z v).center2 ≤ R := fun v => (norm_truncation_le (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := exists_disjoint_primes_for_integer_shifts (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have hEvalEqSub : ∀ v, TowerAuxiliary.supportLinearForm E v p = u - N v := coordinate_at_nat_point C u
  have main := hTowerIneq A E p 𝔓 isCoprime_one_right hp hd
  have sec := hSections A E (2 * E.degree2) (by omega) hR1
  simp only [hEvalEqSub] at main
  rw [height_nat_point_eq_log hu] at main
  set y := E.eval2 ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := centered_norm_sq_lower_estimate2 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := log_le_log_abs_sub_of_neg hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have hPrimeSumLe : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.bracket2 ℓ).b y ((A.bracket2 ℓ).nu2 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (norm2 y.center2 * ∑ v, norm2 (E.z v).center2) + L * (norm2 y.center2 * ∑ v, norm2 (E.z v).center2) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.bracket2 ℓ).b y ((A.bracket2 ℓ).nu2 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (norm2 (E.z v).center2 * norm2 y.center2) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => log_mul_pairing_le_norm_mul ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (normOf_nonneg _) hGenericFiberEstimate)
      exact (IntegralEvaluation.factor_log_sum_le _ _).trans (log_abs_sub_le_of_neg hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, norm2 (E.z v).center2 ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => norm2 (E.z v).center2) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, norm2 (E.z v).center2 := Finset.sum_nonneg fun v _ => normOf_nonneg _
  have prod : L * (norm2 y.center2 * ∑ v, norm2 (E.z v).center2) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq hTotalRadiusEq) hS hS0 (by positivity)) hL
  have hLogHeightRadiusLe : Real.log (2 * E.H * E.degree2) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.H_eq_map_weight, hTotalRadiusEq, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogRadiusEq : Real.log (2 * (E.degree2 : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [hTotalRadiusEq, mul_assoc]
  rw [hLogRadiusEq, hTotalRadiusEq] at main
  rw [hTotalRadiusEq] at mid sec hLogHeightRadiusLe
  simp only [← hy] at mid
  have component2 : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.component2]
  have hFiberInvariantEq : ∀ v, norm2 (E.z v).center2 = norm2 (z v).center2 := fun v => by rw [C.component2]
  simp only [Finset.sum_neg_distrib, component2] at sec
  simp only [hFiberInvariantEq] at hPrimeSumLe prod hS0 ⊢
  have hKSqTermLeCube : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have hRadiusLogTermNonneg : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have hLogBoundMulSq := mul_le_mul_of_nonneg_right hLogHeightRadiusLe (sq_nonneg ((k : ℝ) * R))
  have hEvalErrorExpansion : evaluationError 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold evaluationError; ring
  have hCubeTermNonneg : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end ArithmeticCore.NumberFields.BoxEstimates
