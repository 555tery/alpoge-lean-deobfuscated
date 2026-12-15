/- Reading edition
Combines derivative lower bounds, counts along vertical fibers and dyadic estimates to
obtain a power-saving count for polynomial values in a power-shaped region.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial
open scoped Polynomial

namespace PowerRegionCounting

theorem cast_val_eq_real_aeval (f : BinaryPolynomial2) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : BinaryPolynomial2) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem eval_slice (f : BinaryPolynomial2) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem derivative_slice (f : BinaryPolynomial2) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem iterated_derivative_slice (f : BinaryPolynomial2) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_slice, ih]

theorem int_card_le_interval_length_add_one (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem card_le_interval_mul_fiber_bound (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have hMBound : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have hFiberSum : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have hCompat : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine int_card_le_interval_length_add_one _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ hFiberSum
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right hCompat hMBound

theorem power_region_abs_iff {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem power_bound_of_derivative_estimates (v C K e ε m F G : ℝ) (k : ℕ) (hWitness : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (hLow4 : e * v ^ m ≤ G) (hInd2 : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have hNz2 : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos hNz2 _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK hNz2.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast hNz2.le, Real.rpow_add hNz2, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add hNz2]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := hLow4.trans (hInd2.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem card_le_power_saving_bound (l μ ρ e smallCols C1 kUpper B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ smallCols) (hOneLe2 : 0 < C1)
    (hKu : 0 ≤ kUpper) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ kUpper * B ^ l * (B + 1))
    (h2 : card ≤ kUpper * B ^ l * (smallCols * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * kUpper + kUpper * smallCols * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have hkBound : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hRhoPos : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have hNBound : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have hNBound2 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg hNBound.le _
  have hAbsLogLe : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have hScaleBound41 : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg hOneLe2.le _
  have heBound2 : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have hRest : 0 ≤ kUpper * smallCols * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases hCases : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hCases (by positivity)
    have e3 : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ kUpper * B ^ l * (B + 1) := h1
      _ = kUpper * (B ^ l * (B + 1)) := by ring
      _ ≤ kUpper * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left e3 hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at hCases
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hRhoPos.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow hOneLe2.le hNBound.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' hScaleBound41
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have hkReal : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have hBeta : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ hkReal]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow hNBound.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have hMuBound3 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow hNBound.le hCases.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNBound _) hMuBound3 hBeta
      have hComp10 : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul hNBound.le, ← Real.rpow_add hNBound, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ heBound2
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg hNBound.le _)
        _ = _ := hComp10
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ kUpper * B ^ l * (smallCols * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = kUpper * smallCols * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ kUpper * smallCols * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem pow_sub_le_mul_abs_val_of_lower_bound (f : BinaryPolynomial2) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (hLamBound2 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (hKappaAtA : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (hLow4 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood lam a κ c)
    (hInd2 : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * budget z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨hLt, hz2⟩ := hz
  have hWitness : 1 ≤ (z.2 : ℝ) := by linarith
  have hNz2 : 0 < (z.2 : ℝ) := by linarith
  have hEvalEq : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hWitness hLamBound2
  have hValueNeZero5 : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos hNz2 _
  obtain ⟨hu1, hu2⟩ := power_region_abs_iff.1 hLt
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hValueNeZero5) hu1
  have hBudgetNonneg4 : 0 ≤ budget z := by unfold budget; positivity
  have hAtomCount2 : budget z ≤ (2 + a + κ) * z.2 := by
    unfold budget
    rw [abs_of_pos hu0, abs_of_pos hNz2]
    nlinarith
  refine power_bound_of_derivative_estimates (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k hWitness (by linarith) he
    (hLow4 _ _ hLt hz2) ?_
  rw [← cast_val_eq_real_aeval]
  refine hInd2.trans ?_
  have hCNonneg : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos hNz2]; linarith
  have h3 : budget z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow hBudgetNonneg4 hAtomCount2 hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg hCNonneg h4) k
  gcongr


theorem card_le_of_value_lower_bound (f : BinaryPolynomial2) (lam μ : ℚ) (a κ c e smallCols B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (hKappaAtA : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (hKAux8 : (k : ℝ) < μ)
    (hLow4 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ smallCols * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ smallCols * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | hNonzero
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' hNonzero) (V.max' hNonzero) _ N V hL hN ?_ ?_
    · intro t ht
      rw [iterated_derivative_slice, eval_slice]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨hMinLe2, hMinimal4, hMinSpec3, -⟩ := hV _ (V.min'_mem hNonzero)
      obtain ⟨heEstimate2, -, -, -⟩ := hV _ (V.max'_mem hNonzero)
      have hSumLe2 : B ≤ t := le_trans hMinSpec3 h1
      have hPos12 : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' hNonzero : ℝ) := by linarith
      have hUApprox : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [power_region_abs_iff] at hMinLe2 heEstimate2 ⊢
        have m1 : ((V.min' hNonzero : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have rho_inv_mul_rho : t ^ (lam : ℝ) ≤ ((V.max' hNonzero : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow hPos12.le h2 hl.le
        have hBound2_2 := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have hMul2 := mul_le_mul_of_nonneg_left rho_inv_mul_rho (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [hMinLe2.2, heEstimate2.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := hLow4 _ _ hUApprox (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [eval_slice]
      exact (hV n hn).2.2.2


theorem card_le_of_power_region (f : BinaryPolynomial2) (lam μ : ℚ) (a κ c e smallCols B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (hLamBound2 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (hKappaAtA : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (hKAux8 : (k : ℝ) < μ)
    (hLow4 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ smallCols * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (smallCols * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have hAbsLogLe : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have hTwoPow4 : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hLamBound2
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, routing_lower_bound⟩ := power_region_abs_iff.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have hFirstProduct := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have hSecondProduct := mul_le_mul_of_nonneg_left (p2.trans hTwoPow4) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := int_card_le_interval_length_add_one ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      smallCols * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine card_le_of_value_lower_bound f lam μ a κ c e smallCols B N k u hl hκ hKappaAtA he hB hN hKAux8 hLow4 hCs _ ?_
    intro v hWitness
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hWitness
    obtain ⟨hzBound3, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z hzBound3
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have hOneLeM2 := card_le_interval_mul_fiber_bound T _ _ _ hxy hu hM1
  have hMGeTwo := card_le_interval_mul_fiber_bound T _ _ _ hxy hu hM2
  constructor
  · exact hOneLeM2.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact hMGeTwo.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end PowerRegionCounting

open PowerRegionCounting in
theorem assemble_power_region_count : GenericRootAssembly := by
  intro hCBound hD2 hSub hPowLe8 f lam μ a hTop hLamBound hOneLeLam ha hk hμ
  obtain ⟨κ, c, e, hκ, hKappaAtA, hc, he, hT⟩ := hPowLe8 f lam μ a hTop hLamBound ha
  set k := edgeRootMultiplicity f lam μ a with hkDef2
  have hkReal : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast hLamBound
  have hLamBound2 : (lam : ℝ) ≤ 1 := by exact_mod_cast hOneLeLam
  have hMuEstimate2 : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have hkBound : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKappaLtA : κ < a := by linarith
  have hKAux8 : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with hEpsDef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, hCEstimate⟩ := hCBound f ε hε
  obtain ⟨smallCols, hCs⟩ := hSub k hkReal
  have hCsNonneg : 0 ≤ smallCols := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with hRhoDef
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [hEpsDef]
      field_simp
    rw [hRhoDef, this]
    linarith
  have hRhoPos : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with hCOneDef3
  have hOneLe2 : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have hHeightBound4 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz hEstimate11
    have hInd2 := hCEstimate z hEstimate11 k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at hInd2
    exact pow_sub_le_mul_abs_val_of_lower_bound f lam μ a κ c e C ε k hLamBound2 hκ hKappaLtA hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz hInd2
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with hDeltaDef
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one hRhoPos]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set kUpper : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * kUpper + kUpper * smallCols * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine hD2 f H (curveNeighborhood lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [curveNeighborhood, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz hEstimate11
    have h1 := hHeightBound4 z hz hEstimate11
    simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have hNz2 : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul hNz2.le, mul_one_div_cancel hRhoPos.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hNz2.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow hOneLe2.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have hCount2 := card_le_of_power_region f lam μ a κ c e smallCols B N k hl hLamBound2 hκ hKappaLtA he hB (by linarith) hKAux8
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨hzLeS, -, hZBound2, hZSpec15, hZFinal⟩ := hTm z hz
        simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_intCast] at hzLeS
        rw [cast_val_eq_real_aeval] at hZBound2
        exact ⟨hzLeS.1, hzLeS.2, hZSpec15, hZFinal, hZBound2⟩)
    have hNBound2 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with hETBound | ⟨z, hz⟩
    · rw [hETBound, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg hOneLe2.le _)) hNBound2
    · obtain ⟨hzLeS, hHEval2, hZBound2, hNotMem, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) hNotMem hRhoPos.le
          _ ≤ C1 * |(val f z : ℝ)| := hHeightBound4 z hzLeS hHEval2
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left hZBound2 hOneLe2.le
      have := card_le_power_saving_bound lam μ ρ e smallCols C1 kUpper B N T.card k hkReal hl hMuEstimate2 hρ he hCsNonneg hOneLe2
        (by linarith) hB hN hBN hCount2.1 hCount2.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNBound2)

end ArithmeticCore.Deduction2.BinaryValues2
