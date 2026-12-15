/- Reading edition
Combines prime selection, coprimality from norm valuations, compatibility of row
operations, and numerical parameter estimates to establish the transfer bound.
-/

import P.NumberFields.L.LiftDegreeAndFactorialBoundsPart2
import P.Auxiliary.L.LogarithmicPrimeFactorization
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace
open NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)

namespace TransferBound
theorem exists_prime_small_weight {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes} (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem is_coprime_of_padic_val_norm_lt_one {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0) {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs := ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem scale_rows_comm_combine {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    scaleRows (fun α => if ∃ β, bot β = α then t else 1) (addRowsWithCoefficients top bot (fun _ => t * N) w) =
      addRowsWithCoefficients top bot (fun _ => N) (scaleRows (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [scaleRows, addRowsWithCoefficients, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ => Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
theorem parameter_estimates2 (h : L.ParameterConditions) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := CutParameterBounds.parameter_estimates2 h
  obtain ⟨hFlatRep, -, hDegree18, -⟩ := LiftParameterBounds.parameter_estimates2 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hRange23⟩ := un.range
  have hExcept := un.levelBounds3.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, sizeLogCost, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, Db, hHeightCondition⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ hOneLeU hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ hOneLeU
  have hOneLeLam : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have hundred_le_lam : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) hOneLeLam
  have hOneLeRho : (1 : ℝ) ≤ L.ρ := hundred_le_lam.trans (Nat.le_ceil _)
  have hRhoLeTwicePowMulLam : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.additionLawsExistIff.nonneg
  have ten_pow_eight_le_T := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 := (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_, ?_, ?_, ?_⟩
  · rw [LiftParameters.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤ 40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans hOneLeLam) (show 19 < 30 by norm_num), mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans hOneLeLam)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num), le_mul_of_one_le_right (zero_le_one.trans (one 30)) hOneLeLam, one 3]
  · have hPowThirteenRhoLe : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.depth5 := by exact_mod_cast hFlatRep
    have hPowSixRhoLe : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.depth5 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         hOneLeU (by norm_num)) (by positivity)).trans hPowThirteenRhoLe
    have hOneLeWidth : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
    have hCoeffMulWidthCubeNonneg : 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 := by positivity
    have hJLeTop : L.J ≤ L.top := by
      rw [LiftParameters.top]
      exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hOneLeU (one_le_pow₀ hOneLeLam))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤ 2 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans (show _ ≤ 2 * (L.S.depth5 : ℝ) ^ 2 by
        linarith [le_self_pow₀ hOneLeWidth two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowSixRhoLe c0) (by positivity))).trans_eq (by ring)
    have t₂ : boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤ 2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) := by
      rw [boxErrorTerm]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans (mul_le_mul_of_nonneg_left hPowThirteenRhoLe
        (by positivity))) (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hPowThirteenRhoLe 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have levelBounds3 : 12 * L.S.Db ≤ L.S.levelBounds3 := by
      have hHeightNonneg : 0 ≤ L.S.Db := le_trans (by positivity) Db
      rw [IntervalDimensionModel.levelBounds3, le_div_iff₀ L.S.inv_sq_pos, IntervalDimensionModel.sizeLogCost]
      linarith [mul_le_of_le_one_right hHeightNonneg hHeightCondition, show 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w hCoeffMulWidthCubeNonneg (show 0 < 60 by norm_num), w hCoeffMulWidthCubeNonneg (show 26 < 60 by norm_num), w ten_pow_eight_le_T (show 0 < 50 by norm_num),
      w ten_pow_eight_le_T (show 6 < 50 by norm_num), w ten_pow_eight_le_T (show 26 < 50 by norm_num), w ten_pow_eight_le_T (show 32 < 50 by norm_num)]
  · rw [boxErrorTerm]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) hOneLeRho)))
end TransferBound
open TransferBound

theorem transfer_bound_step : transferBoundStep := by
  intro hPrimeDensity house move hBoxBound metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y y' g t s Y c hCoordFamily hWidthParams hCLeU
    hLocalNames obj rep of_affine_compatible hY hCardLeUPow ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, CutParameterBounds.CutParameters L K k := ⟨_, _, CutParameterBounds.parameter_estimates2 hN⟩
  obtain ⟨hFlatRep, Db, hDegree18, -⟩ := LiftParameterBounds.parameter_estimates2 hN
  obtain ⟨space, root, one, total, hSpaceProperty⟩ := parameter_estimates2 hN
  obtain ⟨𝒬, hQProperty, many⟩ := hN.aux
  have M := hPrimeDensity L.S
  obtain ⟨h0, -, hT, -, -, -, -, hHeightBound⟩ := un.height
  obtain ⟨-, -, -, x1, hRange23⟩ := un.range
  have hExcept := un.levelBounds3.2.2.1
  have hNCond := hN.piBound2.1
  have hRangeProperty := un.hPointwiseEstimate4.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.sizes2.1
  have hCEpsLe : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCLeU) (by linarith)
  have hCMuLe : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCLeU) (by linarith)
  have hBoxEstimate : L.S.StructuralData Z (95 * L.π) := fun P hP => ((hBoxBound Z _ L.x hCoordFamily).1 L.S hWidthParams.hundred_le_lam P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left hWidthParams.card))
      zero_le_two) (Real.exp_pos _).le).trans un.piBound2).trans (by linarith))⟩
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.defect_translate _ 0, A.D_smul_translate, NNReal.coe_natCast]
  have hDSmul : ∀ a : finiteRenamingGroup, A.D (a • y) = A.D y := fun a => A.D_modularAction a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ, logWeightedSumBound f ((L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y → dist
        ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) ((A.bracket2 q).nu2 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.CoordPolynomial, u = fun α => if ∃ β, bot β = α then (t i : A.CoordPolynomial) else 1 := ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.CoordPolynomial) (2 * L.J) (by exact_mod_cast t0) ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.IsFrameApproximationAtPrime P Z (scaleRows u w) (orderIndicator o) y (c * L.ε) (95 * L.π) ∧ ∀ N : ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients top bot (fun _ => N) (scaleRows u w)) (orderIndicator o) (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP hWidthParams.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := of_affine_compatible (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hCoordFamily.1 o₁ o₂
      rw [hu, ← scale_rows_comm_combine hLocalNames.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP hWidthParams.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (scaleRows u w) o top bot y (fun v => g (t i * -((v : ℕ) + 1))) c _ hWidthParams.order
      (le_of_add_le_left hWidthParams.sum) hLocalNames obj (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : finiteRenamingGroup), (N : ℝ) ≤ Real.exp Y → L.S.IsWittRepresentation Z (addRowsWithCoefficients top bot (fun _ => (N : A.CoordPolynomial)) (scaleRows u w))
        (orderIndicator o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) → ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.bracket2 q).nu2 ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.eval2 N)) ((A.bracket2 q).nu2 ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hNCondition, hNBound⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have hMetricBound := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ hBoxEstimate
        ⟨hNCondition.1, hNCondition.2.1.mono hFlatRep, hNCondition.2.2.trans Db⟩
        ⟨(obj.1.modularAction a).smul _, ((FiltrationApproximation.isIntegerStep_modularAction obj.2.1 a).smul _).mono hFlatRep, by
          rw [scale, hDSmul]
          refine ((mul_le_mul_of_nonneg_left (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans Db⟩ hNBound
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at hMetricBound
      refine ((A.bracket2 q).center_properties _ _).1.trans ((Filtration2.dist_truncation_le hm _ _).trans ?_)
      rw [MetricCone.dist_smul_smul, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1)) (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← MetricCone.dist_smul_smul, ← mul_smul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_natCast]
      refine hMetricBound.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.additionLawsExistIff.saturated_of_lift_base.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small hQCondition => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => hDSmul _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show addRowsWithCoefficients top bot (fun _ => ((0 : ℕ) : A.CoordPolynomial)) (scaleRows u w) = scaleRows u w by
          funext α l; simp [addRowsWithCoefficients]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans hQCondition) (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.CoordPolynomial)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero) (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith) (zero_le_one.trans m1)]
  choose f hBounds19 controlled_approx_of_same_point using steps
  have hUSixPos : 0 < L.U ^ 6 := pow_pos (by have := hN.sizes2.1; omega) 6
  have hSmulObj := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.additionLawsExistIff.box.box _ y' (L.U ^ 6 * L.ρ) (Nat.mul_pos hUSixPos (by have := un.weight.2.2.2; omega)) hSmulObj obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ hUSixPos))).1
  have d1 := A.one_le_dim2
  obtain ⟨q, hq, small⟩ := exists_prime_small_weight (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J)) (g := fun q =>
    A.B.mapVector q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hBounds19 i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have ten_pow_eight_le_T := h0.trans hT
        linarith [A.D_nonneg (hSmulObj.box obj'.1), obj'.2.2, mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤ (L.U : ℝ) ^ 13 by exact_mod_cast hCardLeUPow)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasSum_log_mul_padicValInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hDegree18 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hBounds19 i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (hQProperty q hq).1, (hQProperty q hq).2, is_coprime_of_padic_val_norm_lt_one sne (by linarith), fun m m0 => ⟨?_, fun i =>
    controlled_approx_of_same_point i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (hBounds19 i).1 q) (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.bracket2 q).b ((m : ℝ≥0) • y') ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) - pairing2 ((m : ℝ≥0) • y).center2 ((m : ℝ≥0) • y').center2 ≤ _ :=
    L.S.additionLawsExistIff.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 hUSixPos
  rw [← Filtration2.translate_zero ((m : ℝ≥0) • y'), (A.bracket2 q).busemann_smul_shift, Filtration2.translate_zero, Filtration2.truncation_smul, Filtration2.truncation_smul, inner_smul_smul, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : norm2 y'.center2 ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normOf_nonneg _) norm 2) (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith) (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1), mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
