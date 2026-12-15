/- Reading edition
Bounds polynomial values by coefficient sums and shows a nonstable, nonoscillating
conjugation-closed class has a nonreal dominant root of maximal degree, positive.
-/

import P.Roth.C.ClassificationProofPlanStatements

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem norm_eval_le_coeff_sum_pow {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem complex_dominant_root_of_unstable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (hBeta : ∀ i, β i ≠ 0) (hQNonneg : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬IsStableClass2 β Q) (hL : ¬IsOscillatingClass2 β Q) :
    1 ≤ maximalDominantDegree β Q ∧ ∃ j ∈ maximalModulusIndices β,
      β j ≠ (dominantModulus2 β : ℂ) ∧ (Q j).natDegree = maximalDominantDegree β Q := by
  have hL' : ∀ m, 0 ≤ dominantLead2 β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ maximalModulusIndices β, ‖β i‖ = dominantModulus2 β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have hiZeroSpec : i0 ∈ maximalModulusIndices β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold dominantModulus2
    rw [hiBound3]
    exact (coe_nnnorm _).symm
  have hρ : 0 < dominantModulus2 β := by
    rw [← hnorm i0 hiZeroSpec]
    exact norm_pos_iff.mpr (hBeta i0)
  obtain ⟨hInvJNonneg, hjDominant, hj0⟩ := Finset.exists_mem_eq_sup (maximalModulusIndices β) ⟨i0, hiZeroSpec⟩
    fun i => (Q i).natDegree
  change maximalDominantDegree β Q = (Q hInvJNonneg).natDegree at hj0
  have hle : ∀ i ∈ maximalModulusIndices β, (Q i).natDegree ≤ maximalDominantDegree β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ maximalDominantDegree β Q := by
    by_contra he
    have he0 : maximalDominantDegree β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have hVAux5 : realDominantPart β Q x m = dominantLead2 β Q m := by
      unfold realDominantPart dominantLead2
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [hVAux5]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ maximalModulusIndices β, (Q i).natDegree = maximalDominantDegree β Q →
      β i = (dominantModulus2 β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have hBetaTop : β hInvJNonneg = (dominantModulus2 β : ℂ) := htop hInvJNonneg hjDominant hj0.symm
  have hLow4 : ∀ i ∈ (maximalModulusIndices β).erase hInvJNonneg, (Q i).natDegree < maximalDominantDegree β Q := by
    intro i hi
    obtain ⟨hNonzero, down3⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i down3) fun hd => hNonzero (hinj ((htop i down3 hd).trans hBetaTop.symm))
  obtain ⟨j, hj, hjAux3⟩ := hconj hInvJNonneg
  have hRankLe7 : j = hInvJNonneg := hinj (by rw [hj, hBetaTop, Complex.conj_ofReal])
  rw [hRankLe7] at hjAux3
  obtain ⟨c, hc⟩ : ∃ c, (Q hInvJNonneg).coeff (maximalDominantDegree β Q) = c := ⟨_, rfl⟩
  have hcReal : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (maximalDominantDegree β Q)) hjAux3
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (hQNonneg hInvJNonneg)
  have hlead : ∀ m, dominantLead2 β Q m = c.re * dominantModulus2 β ^ m := by
    intro m
    unfold dominantLead2
    rw [← Finset.add_sum_erase _ _ hjDominant,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (hLow4 i hi), zero_mul],
      add_zero, hBetaTop, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hcRePos : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← hcReal, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q hInvJNonneg).eraseLead = R := ⟨_, rfl⟩
  have hDegR : R.natDegree < maximalDominantDegree β Q := by
    have := eraseLead_natDegree_le (Q hInvJNonneg)
    rw [hR] at this
    omega
  have hCoeffNe10 : Q hInvJNonneg = R + C c * X ^ maximalDominantDegree β Q := by
    have := eraseLead_add_C_mul_X_pow (Q hInvJNonneg)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (maximalDominantDegree β Q), ‖R.coeff k‖) +
      ∑ i ∈ (maximalModulusIndices β).erase hInvJNonneg,
        ∑ k ∈ Finset.range (maximalDominantDegree β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxM : M ≤ x * c.re := (div_le_iff₀ hcRePos).mp ((le_max_right _ _).trans hx)
  have hRhoAux4 : ∀ i ∈ maximalModulusIndices β, ‖β i ^ m‖ = dominantModulus2 β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ maximalModulusIndices β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ maximalDominantDegree β Q * dominantModulus2 β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β hInvJNonneg ^ m +
          ∑ i ∈ (maximalModulusIndices β).erase hInvJNonneg, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ hjDominant, hCoeffNe10, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      hBetaTop]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β hInvJNonneg ^ m +
      ∑ i ∈ (maximalModulusIndices β).erase hInvJNonneg, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (maximalDominantDegree β Q - 1) * dominantModulus2 β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β hInvJNonneg ^ m‖ ≤ (∑ k ∈ Finset.range (maximalDominantDegree β Q),
        ‖R.coeff k‖) * x ^ (maximalDominantDegree β Q - 1) * dominantModulus2 β ^ m := by
      rw [norm_mul, hRhoAux4 hInvJNonneg hjDominant]
      exact mul_le_mul_of_nonneg_right (norm_eval_le_coeff_sum_pow hDegR hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (maximalModulusIndices β).erase hInvJNonneg, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (maximalModulusIndices β).erase hInvJNonneg, ∑ k ∈ Finset.range (maximalDominantDegree β Q),
          ‖(Q i).coeff k‖) * x ^ (maximalDominantDegree β Q - 1) * dominantModulus2 β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, hRhoAux4 i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (norm_eval_le_coeff_sum_pow (hLow4 i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold realDominantPart
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have hTailBound := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β hInvJNonneg ^ m +
    ∑ i ∈ (maximalModulusIndices β).erase hInvJNonneg, (Q i).eval (x : ℂ) * β i ^ m))).1
  have hPowBound8 : x ^ maximalDominantDegree β Q = x ^ (maximalDominantDegree β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have hProdBound : 0 ≤ x ^ (maximalDominantDegree β Q - 1) * dominantModulus2 β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr hxM)
  rw [hPowBound8]
  nlinarith [hTailBound, hw, hProdBound]

theorem complex_dominant_root_exists_holds (hcan : ClassFormCanonical) : ComplexDominantRootExists := by
  intro k H a u hu r hr s β Q hEvalEq6 hs hS hL
  exact complex_dominant_root_of_unstable hEvalEq6.1 hEvalEq6.2.1 hEvalEq6.2.2.1 hs
    (hcan k H a u hu r hr s β Q hEvalEq6).2.2 hS hL

end ArithmeticCore.Roth2.Positivity2
