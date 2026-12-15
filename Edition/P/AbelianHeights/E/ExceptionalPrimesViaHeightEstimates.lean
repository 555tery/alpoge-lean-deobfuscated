/- Reading edition
Combines logarithmic height estimates for minimal polynomial derivatives and denominator
prime bounds to derive the exceptional primes statement from its assumed height
hypothesis.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module IsDedekindDomain

section EffectiveMixedShimuraModelForm

variable {K : Type} [Field K] [NumberField K]

private lemma logHeight_natCast_le7 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma log_height_one_int_cast_le (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using logHeight_natCast_le7 (K := K) c.natAbs

private lemma log_natCast_mono2 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma log_height_one_rat_cast_le (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := log_height_one_int_cast_le (K := K) c.num
  have h2 := log_height_one_int_cast_le (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact log_natCast_mono2 (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact log_natCast_mono2 (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma log_height_one_aeval_rat_polynomial_le (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact log_height_one_rat_cast_le _

private lemma logHeight_mvPoly_aeval_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact log_height_one_int_cast_le _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma logHeight_le_of_projective_bound {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end EffectiveMixedShimuraModelForm

section Primes

private lemma sum_log_prime_factors_le_log {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        log_natCast_mono2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma sum_union_le_add_of_nonneg {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma sum_biUnion_le_sum_of_nonneg {α : Type} [DecidableEq α] (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_add_of_nonneg (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def denominatorPrimes (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma natDenominator_ne_zero2 (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma sum_log_denominatorPrimes_le (β : K) :
    ∑ q ∈ denominatorPrimes β, Real.log q ≤ logHeight₁ β := by
  have h0 := natDenominator_ne_zero2 β
  refine (sum_log_prime_factors_le_log h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma natCast_not_mem_of_not_dvd (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma valuation_le_one_of_integral_mul (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (natCast_not_mem_of_not_dvd w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma valuation_le_one_of_good_prime (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (hNotPrimeFactor : q ∉ denominatorPrimes β) :
    w.valuation K β ≤ 1 := by
  refine valuation_le_one_of_integral_mul w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => hNotPrimeFactor (Nat.mem_primeFactors.2 ⟨hq, h, natDenominator_ne_zero2 β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma valuation_algebraMap_le_one5 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (hNotPrimeFactor : q ∉ denominatorPrimes β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine valuation_le_one_of_integral_mul w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => hNotPrimeFactor (Nat.mem_primeFactors.2 ⟨hq, h, natDenominator_ne_zero2 β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma valuation_eq_one_of_both_le_one (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Main

private lemma logHeight_minpoly_derivative_le {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B SubmoduleSystems : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ SubmoduleSystems) (hB : 0 ≤ B) (hBc : 0 ≤ SubmoduleSystems) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (SubmoduleSystems + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlog : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (log_height_one_aeval_rat_polynomial_le p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have hPointwise : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (SubmoduleSystems + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ SubmoduleSystems + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := logHeight_natCast_le7 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have hInt2 : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) hdNonneg
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum hPointwise
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (SubmoduleSystems + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (SubmoduleSystems + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (SubmoduleSystems + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma derivative_bound_arith {w d T P C' size2 : ℝ} (hw : 0 ≤ w) (hWLe15 : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ size2) :
    w * size2 + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + size2) + d * (w * (P * T))) ≤
      w * ((size2 + (d + 1) * (2 * (C' * (d * P + 1) + size2) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans hWLe15
  have hPTNonneg : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * size2 ≤ w * (size2 * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right hWLe15 hPTNonneg
    linarith
  have e3 : 2 * w * (C' * (w * (P * T) + 1) + size2) ≤ 2 * w * (C' * ((d * P + 1) * T) + size2 * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have hEstimate12 := mul_le_mul_of_nonneg_left (add_le_add_left e3 (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have hRelBound : w * (size2 * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      size2 * T)) = w * ((size2 + (d + 1) * (2 * (C' * (d * P + 1) + size2) + d * P)) * T) := by ring
  have hSix2 : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + size2) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + size2)) := by ring
  linarith

private lemma linear_bound_arith {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma combined_bound_arith {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (hATNonneg : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hATNonneg) hN
  have t2 := mul_le_mul_of_nonneg_right hw hATNonneg
  linarith

theorem exceptional_primes_from_heights : ExceptionalPrimesFromHeights := by
  intro hCAux 𝒞 g d squareCoords C₀ a₀ α
  obtain ⟨complementDigitSum, hCProp⟩ := hCAux d
  obtain ⟨P, hP, hConstantLe⟩ : ∃ P : ℝ, 0 ≤ P ∧ C₀ ≤ P :=
    ⟨max C₀ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C', hC', hDigitSumLe⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ complementDigitSum ≤ C' :=
    ⟨max complementDigitSum 0, le_max_right _ _, le_max_left _ _⟩
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [hdNonneg])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  have hK2 : ∀ f, 0 ≤ ∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ) := fun f =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hKf : ∀ f, 0 ≤ (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P := fun f =>
    add_nonneg (hK1 f) (mul_nonneg (hK2 f) hP)
  obtain ⟨sizeTerm, hAAux, hSupportLogBound⟩ : ∃ sizeTerm : ℝ, 0 ≤ sizeTerm ∧ ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ sizeTerm :=
    ⟨_, Finset.sum_nonneg fun f _ => hKf f,
      fun f => Finset.single_le_sum (fun f _ => hKf f) (Finset.mem_univ f)⟩
  obtain ⟨logDegTerm, hTermNonneg, hLogCeilBound2⟩ : ∃ logDegTerm : ℝ, 0 ≤ logDegTerm ∧ Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) = logDegTerm :=
    ⟨Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P),
      add_nonneg hlg (mul_nonneg (by linarith only [hdNonneg]) (add_nonneg (mul_nonneg zero_le_two
        (add_nonneg (mul_nonneg hC' (add_nonneg (mul_nonneg hdNonneg hP) zero_le_one)) hlg))
        (mul_nonneg hdNonneg hP))), rfl⟩
  obtain ⟨A, hPLeA, hAuxLeA, hSystemLeA⟩ : ∃ A : ℝ, P ≤ A ∧ sizeTerm ≤ A ∧ logDegTerm ≤ A :=
    ⟨P + sizeTerm + logDegTerm, by linarith only [hAAux, hTermNonneg], by linarith only [hP, hTermNonneg],
      by linarith only [hP, hAAux]⟩
  have hA : 0 ≤ A := hP.trans hPLeA
  refine ⟨P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2), ?_⟩
  intro L L' _ _ _ _ _ t y D n hGood hvalid hbdd hProdAux2 hProd hx hG hn hLogN2
  classical
  have hIndexJ : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize hTDef : normalizedLogHeight3 t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [hIndexJ, hTDef]
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hATNonneg : 0 ≤ A * T := mul_nonneg hA hT0
  have hPTNonneg : 0 ≤ P * T := mul_nonneg hP hT0
  have hDegreeBound11 : finrank ℚ L' ≤ d := hGood.1
  have hFieldL : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have hWLe15 : finrank ℚ L ≤ d := hFieldL.trans hDegreeBound11
  have hCastDegreeBound : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hDegreeBound11
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hWLe15
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hCP : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right hConstantLe hT0
  have hRankMulLe : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPLeA hT0) hw'
  have hxH : ∀ v, logHeight₁ (D.trivialAbelianVariety t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    logHeight_le_of_projective_bound ((hx v).trans hCP)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := logHeight_le_of_projective_bound (hG.trans hCP)
  have hElementHeight : logHeight₁ D.primElt ≤ finrank ℚ L * (P * T) :=
    logHeight_le_of_projective_bound (hProd.trans hCP)
  have hWLe2 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (logHeight_mvPoly_aeval_le (𝒞.W f) (D.trivialAbelianVariety t y) _ hxH).trans
      (linear_bound_arith hw' (hK1 f) hT ((hSupportLogBound f).trans hAuxLeA))
  have hCoeffBound : ∀ k, logHeight₁ ((minpoly ℚ D.primElt).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (hCProp L hWLe15 D.primElt hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    have h0 : 0 ≤ logHeight₁ D.primElt + 1 := by linarith only [zero_le_logHeight₁ D.primElt]
    exact h.trans ((mul_le_mul_of_nonneg_right hDigitSumLe h0).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hElementHeight]) hC'))
  have hDerivativeBound2 : logHeight₁ (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt))) ≤
      finrank ℚ L * (A * T) := by
    have h := (logHeight_minpoly_derivative_le hWLe15 hElementHeight hCoeffBound (mul_nonneg hw hPTNonneg)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw hPTNonneg) zero_le_one))).trans
      (derivative_bound_arith hw hwr hT hP hC' hlg)
    rw [hLogCeilBound2] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSystemLeA hT0) hw)
  have hcPrime : Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.primElt).aeval_derivative_ne_zero (minpoly.aeval ℚ D.primElt)
  have hGNonneg : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.trivialAbelianVariety t y (Sum.inl a₀) ≠ 0 := by
    have h : D.trivialAbelianVariety t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 hGood.2.2.2.2.1)
  obtain ⟨f₀, hWNeZero⟩ : ∃ f₀, MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.trivialAbelianVariety t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.trivialAbelianVariety t y) fun f => MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)),
    (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans hRankMulLe
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans hRankMulLe)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans hRankMulLe)
      · exact (logHeight₁_inv _).le.trans (hWLe2 f₀)
    · exact (hxH v).trans hRankMulLe
    · exact hWLe2 f
  have hBasisHeight : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact hDerivativeBound2
    · exact (logHeight₁_inv _).le.trans hDerivativeBound2
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => denominatorPrimes (e i)) ∪
    Finset.univ.biUnion fun i => denominatorPrimes (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold AuxiliaryPointData.GoodOutsidePrimes AuxiliaryPointData.isPrimitiveAbove AuxiliaryPointData.isIntegralAbove
    refine ⟨fun q hq hBranchBound => ?_, fun q hq hNotPrimeFactor => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 hBranchBound, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ denominatorPrimes (e i) := fun i h => hNotPrimeFactor (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have hESecond : ∀ i, q ∉ denominatorPrimes (e₂ i) := fun i h => hNotPrimeFactor (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have hWitness : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => valuation_le_one_of_good_prime w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      valuation_algebraMap_le_one5 w hq hw (hESecond i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => hWitness w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => hWitness w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => hWitness w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine valuation_eq_one_of_both_le_one w ((map_ne_zero _).2 hcPrime) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact valuation_eq_one_of_both_le_one w hGNonneg (hWitness w hw (Sum.inl 0)) (hWitness w hw (Sum.inl 1))
    · exact valuation_eq_one_of_both_le_one w hx0 (hWitness w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (hWitness w hw (Sum.inl 2))
    · exact valuation_eq_one_of_both_le_one w hWNeZero (hWitness w hw (Sum.inr (Sum.inr f₀))) (hWitness w hw (Sum.inl 3))
  · have hLogQBound : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := sum_union_le_add_of_nonneg
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => denominatorPrimes (e i))
      (t := Finset.univ.biUnion fun i => denominatorPrimes (e₂ i)) hLogQBound
    have s2 := sum_union_le_add_of_nonneg (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => denominatorPrimes (e i)) hLogQBound
    have hSumEstimate3 := sum_biUnion_le_sum_of_nonneg Finset.univ (fun i => denominatorPrimes (e i)) hLogQBound
    have hFrame6 := sum_biUnion_le_sum_of_nonneg Finset.univ (fun i => denominatorPrimes (e₂ i)) hLogQBound
    have hFrame7 : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := sum_log_prime_factors_le_log (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have hFrame8 : ∑ i, ∑ q ∈ denominatorPrimes (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (sum_log_denominatorPrimes_le (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have inv_seven_mem_valuation_subring : ∑ i, ∑ q ∈ denominatorPrimes (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (sum_log_denominatorPrimes_le (e₂ i)).trans (hBasisHeight i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hYNonneg4 := combined_bound_arith (hLogN2.trans hCP) hATNonneg hCastDegreeBound hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    linarith only [s1, s2, hSumEstimate3, hFrame6, hFrame7, hFrame8, inv_seven_mem_valuation_subring, hYNonneg4]

end Main

end ArithmeticCore.AbelianHeights2
