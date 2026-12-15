/- Reading edition
Groups excess prime valuations by class to construct pairwise coprime factors and bounded
Bézout coefficients, controlling a weighted valuation sum by logarithmic heights.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData

namespace ArithBounds

open ArithmeticCore (integerLogHeight)

private theorem integerLogHeight_nonneg (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem integerLogHeight_mono_abs2 {x y : ℤ} (h : |x| ≤ |y|) : integerLogHeight x ≤ integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem integerLogHeight_mul_le2 (x y : ℤ) : integerLogHeight (x * y) ≤ integerLogHeight x + integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem integerLogHeight_natCast {n : ℕ} (hn : 1 ≤ n) : integerLogHeight (n : ℤ) = Real.log n := by
  unfold ArithmeticCore.integerLogHeight
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem abs_le_of_dvd_of_ne_zero {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem integer_log_height_le_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : integerLogHeight x ≤ integerLogHeight y :=
  integerLogHeight_mono_abs2 (abs_le_of_dvd_of_ne_zero h hy)

private theorem finite_support_and_log_factorization (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def reducedBezoutA (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def adjustedBezoutB (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem bounded_bezout_identity {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    reducedBezoutA m n * m + adjustedBezoutB m n * n = 1 ∧ 0 ≤ reducedBezoutA m n ∧
      reducedBezoutA m n < n ∧ |adjustedBezoutB m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
  have hNonneg22 : 0 ≤ reducedBezoutA m n := Int.emod_nonneg _ hn'.ne'
  have hLt3 : reducedBezoutA m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : reducedBezoutA m n * m + adjustedBezoutB m n * n = 1 := by
    unfold reducedBezoutA adjustedBezoutB
    linear_combination m * h2 - h1
  refine ⟨hsum, hNonneg22, hLt3, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have hNegAbsLe := neg_abs_le m
  have p1 : 0 ≤ reducedBezoutA m n * (|m| + m) := mul_nonneg hNonneg22 (by linarith)
  have p2 : 0 ≤ reducedBezoutA m n * (|m| - m) := mul_nonneg hNonneg22 (by linarith)
  have hRemainderMulAbsNonneg : 0 ≤ ((n : ℤ) - 1 - reducedBezoutA m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra! hc
    have hProdNonneg10 : 0 ≤ (-|m| - 1 - adjustedBezoutB m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have hProdNonneg10 : 0 ≤ (adjustedBezoutB m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section Construction2

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def classExcessExponents : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def factorProduct : ℕ := (classExcessExponents cls a b f).prod (· ^ ·)

private noncomputable def strippedNumerator : ℤ := a f / (factorProduct cls a b f : ℤ)

private noncomputable def strippedGcd : ℕ := Int.gcd (strippedNumerator cls a b f) b

private noncomputable def reducedNumerator2 : ℤ := strippedNumerator cls a b f / (strippedGcd cls a b f : ℤ)

private noncomputable def reducedDenominator2 : ℤ := b / (strippedGcd cls a b f : ℤ)

variable {cls a b f}

private theorem class_of_mem_excess_support {p : ℕ} (hp : p ∈ (classExcessExponents cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold classExcessExponents at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem factorization_class_factor :
    (factorProduct cls a b f).factorization = classExcessExponents cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (class_of_mem_excess_support hp).1

private theorem class_factor_pos : 0 < factorProduct cls a b f := by
  unfold factorProduct Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (class_of_mem_excess_support hp).1.pos _

private theorem class_excess_at_assigned_prime (q : Nat.Primes) :
    classExcessExponents cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold classExcessExponents
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem class_factor_dvd_nat_abs (ha : a f ≠ 0) : factorProduct cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (class_factor_pos cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [factorization_class_factor, Finsupp.le_def]
  intro p
  unfold classExcessExponents
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem prime_dvd_class_factor_spec {p : ℕ} (hp : p.Prime) (h : p ∣ factorProduct cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (factorProduct cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (class_factor_pos cls a b f).ne' h
  rw [factorization_class_factor] at h1 ⊢
  obtain ⟨_, hc⟩ := class_of_mem_excess_support (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold classExcessExponents at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem class_factors_coprime {f f' : φ} (h : f ≠ f') :
    IsCoprime (factorProduct cls a b f : ℤ) (factorProduct cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((prime_dvd_class_factor_spec hp h1).1.symm.trans (prime_dvd_class_factor_spec hp h2).1))

private theorem class_bezout_data_bounds (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (hdNeZero : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := factorProduct cls a b f
    let B := reducedDenominator2 cls a b f
    0 < (u : ℤ) ∧ reducedNumerator2 cls a b f * u * b = B * a f ∧
      reducedBezoutA (B * d f) u * B * d f + adjustedBezoutB (B * d f) u * u = 1 ∧
      integerLogHeight u ≤ integerLogHeight (a f) ∧ integerLogHeight (reducedNumerator2 cls a b f) ≤
          integerLogHeight (a f) ∧ integerLogHeight B ≤ integerLogHeight b ∧
      integerLogHeight (reducedBezoutA (B * d f) u) ≤ integerLogHeight (a f) ∧
      integerLogHeight (adjustedBezoutB (B * d f) u) ≤ integerLogHeight b + integerLogHeight (d f) + 1 := by
  intro u B
  have hu : 0 < u := class_factor_pos cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (class_factor_dvd_nat_abs ha)
  have hQuotientMulU : strippedNumerator cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < strippedGcd cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : reducedNumerator2 cls a b f * strippedGcd cls a b f = strippedNumerator cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * strippedGcd cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hQuotientNeZero : strippedNumerator cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← hQuotientMulU, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have hBDvdB : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu hpDvdProduct => ?_)
    obtain ⟨hc, hlt, hUFactorization⟩ := prime_dvd_class_factor_spec hp hpu
    change u.factorization p = _ at hUFactorization
    rw [Int.natAbs_mul] at hpDvdProduct
    rcases (Nat.Prime.dvd_mul hp).mp hpDvdProduct with hpDvd | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hQuotientNeZero) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have hGcdFactorizationAtP := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr hQuotientNeZero)
        (Int.natAbs_ne_zero.mpr hb))
      have hAbsQuotientMulU : (strippedNumerator cls a b f).natAbs * u = (a f).natAbs := by
        rw [← hQuotientMulU, Int.natAbs_mul, Int.natAbs_natCast]
      have hAbsBMulEq : B.natAbs * strippedGcd cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 hGcdFactorizationAtP
      rw [hAbsQuotientMulU] at e1
      rw [hAbsBMulEq] at e2
      have hBFactorizationPos := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) hpDvd
      have hMinFactorization : min ((strippedNumerator cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (strippedGcd cls a b f).factorization p := hGcdFactorizationAtP.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, hNonneg22, hLt3, hCoprimeEstimate⟩ := bounded_bezout_identity (mul_ne_zero hB0 hdNeZero) hu hcop
  have huLeAbsA : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ abs_le_of_dvd_of_ne_zero hua ha
  refine ⟨hu', ?_, by linear_combination hbz, integer_log_height_le_of_dvd hua ha,
    integer_log_height_le_of_dvd ⟨strippedGcd cls a b f * u, by linear_combination -hQuotientMulU - (u : ℤ) * hA⟩ ha,
    integer_log_height_le_of_dvd hBDvdB hb, integerLogHeight_mono_abs2 (by rw [abs_of_nonneg hNonneg22]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * hQuotientMulU
  · calc integerLogHeight (adjustedBezoutB (B * d f) u) ≤ integerLogHeight (B * d f) := integerLogHeight_mono_abs2 hCoprimeEstimate
      _ ≤ integerLogHeight B + integerLogHeight (d f) := integerLogHeight_mul_le2 _ _
      _ ≤ integerLogHeight b + integerLogHeight (d f) + 1 := by linarith [integer_log_height_le_of_dvd hBDvdB hb]

private theorem weighted_valuation_le_class_sum [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((factorProduct cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have hPadicValQuotient : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [hPadicValQuotient]; push_cast; ring
    _ ≤ ((factorProduct cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [factorization_class_factor, class_excess_at_assigned_prime]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((factorProduct cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((factorProduct cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) hLogQNonneg) (Finset.mem_univ _)

private theorem valuation_sum_le_class_heights [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, integerLogHeight (factorProduct cls a b f : ℤ) := by
  have hfin f := (finite_support_and_log_factorization (factorProduct cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((factorProduct cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((factorProduct cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (weighted_valuation_le_class_sum hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((factorProduct cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, integerLogHeight (factorProduct cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(finite_support_and_log_factorization _).2,
            integerLogHeight_natCast (class_factor_pos cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => integerLogHeight_nonneg _

end Construction2

theorem exists_coprime_factors_with_bounds {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (hNeZero22 : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ integerLogHeight (u f) ≤ integerLogHeight (a f) ∧
            integerLogHeight (A f) ≤ integerLogHeight (a f) ∧
        integerLogHeight (B f) ≤ integerLogHeight b ∧ integerLogHeight (lam f) ≤ integerLogHeight (a f) ∧
            integerLogHeight (mu f) ≤ integerLogHeight b + integerLogHeight (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, integerLogHeight (u f) :=
  ⟨fun f => factorProduct cls a b f, reducedNumerator2 cls a b, reducedDenominator2 cls a b,
    fun f => reducedBezoutA (reducedDenominator2 cls a b f * d f) (factorProduct cls a b f),
    fun f => adjustedBezoutB (reducedDenominator2 cls a b f * d f) (factorProduct cls a b f),
    fun f => class_bezout_data_bounds d hb (hNeZero22 f).1 (hNeZero22 f).2 hd, fun _ _ h => class_factors_coprime h,
    valuation_sum_le_class_heights hb fun f => (hNeZero22 f).1⟩

end ArithBounds
