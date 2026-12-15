/- Reading edition
Combines residue cube counts, periodic box estimates, Euler product tail control, and a
further counting hypothesis to derive a parametric multivariate estimate.
-/

module

public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset

private lemma dvd_eval_sub_eval_of_dvd_sub {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma dvd_eval_add_single_sub_eval {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply dvd_eval_sub_eval_of_dvd_sub
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma prod_prime_powers_le_four_pow (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm k z, pow_mul]
  have h := primorial_le_four_pow z
  unfold primorial at h
  exact Nat.pow_le_pow_left h k

private lemma le_rpow_inv_succ_of_pow_le {M X : ℝ} (a : ℕ) (hM : 0 ≤ M) (hX : M ^ (a + 1) ≤ X) :
    M ≤ X ^ (1 / ((a : ℝ) + 1)) := by
  have h1 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    Real.rpow_le_rpow (pow_nonneg hM _) hX (by positivity)
  have h2 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) = M := by
    rw [one_div, show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero a)
  rwa [h2] at h1

theorem multivariate_bound_of_sieve_estimates : EffectiveDensityFromSieveBounds := by
  intro hFirstStep hCurveAux hIndep9 hTailContraction C hC n F hF e H hFH k hk a b X hX lo hi hIntegralBound5
  set z := largeSquarePrimeCutoff n e H a (3 * b + 2) with hz
  have hEtaPos2 : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have hEtaLe : 1 / ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have hQPos : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  have hQFourth : Q ≤ 4 ^ (k * z) := prod_prime_powers_le_four_pow k z
  set M : ℕ := 6 * n * (b + 1) * 4 ^ (k * z) + 1 with hM
  have hThresholdLe2 : ((largeSquareBoxThreshold C n e H a (3 * b + 2) : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ hX
    exact_mod_cast Nat.le_add_right _ _
  have hMulEq5 : (M : ℝ) ^ (a + 1) ≤ X := by
    refine le_trans ?_ hX
    have h : M ^ (a + 1) ≤ largeSquareBoxThreshold C n e H a (3 * b + 2) + M ^ (a + 1) :=
      Nat.le_add_left _ _
    exact_mod_cast h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left 1 _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hM1) hMulEq5
  have hPos3 : 0 < X := by linarith
  have hL : (M : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    le_rpow_inv_succ_of_pow_le a (by positivity) hMulEq5
  have hLower2 : 0 < X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_pos_of_pos hPos3 _
  obtain ⟨Good, hGrowth9⟩ : ∃ Good : (Fin n → ℤ) → Prop, Good = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have hPeriodic11 : ∀ (x : Fin n → ℤ) (i : Fin n),
      Good (x + Pi.single i (Q : ℤ)) ↔ Good x := by
    intro x i
    subst hGrowth9
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (dvd_eval_add_single_sub_eval F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | Good x} : ℝ) =
      (Q : ℝ) ^ n * partialLocalDensityProduct F k z := by
    subst hGrowth9
    convert hFirstStep n F k z
  have hQAux6 : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast hQPos) n
  have hMainApp := hCurveAux n Good Q hQPos hPeriodic11 lo hi (X ^ (1 / ((a : ℝ) + 1))) hLower2
    fun i => (hIntegralBound5 i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ hQAux6.ne'] at hMainApp
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h3 : ((3 * b + 2 : ℕ) : ℝ) + 1 = 3 * ((b : ℝ) + 1) := by push_cast; ring
  have hLargeX : ∀ X' ≥ ((largeSquareBoxThreshold C n e H a (3 * b + 2) : ℕ) : ℝ), ∀ lo' hi' : Fin n → ℤ,
      IsAdmissibleBox2 X' (1 / ((a : ℝ) + 1)) lo' hi' →
        (largePrimeSquareBoxCount F z lo' hi' : ℝ) ≤ 1 / (3 * ((b : ℝ) + 1)) * #(Icc lo' hi') := by
    intro X' hX' lo' hi' hBounds9
    refine (hTailContraction C hC n F hF e H hFH a (3 * b + 2) X' hX' lo' hi' hBounds9).trans (le_of_eq ?_)
    rw [h3]
    ring
  have hT := hLargeX X hThresholdLe2.ge lo hi hIntegralBound5
  have hD := hIndep9 n F k z (1 / (3 * ((b : ℝ) + 1))) (1 / ((a : ℝ) + 1))
    ((largeSquareBoxThreshold C n e H a (3 * b + 2) : ℕ) : ℝ) hk hEtaPos2 hEtaLe hLargeX
  have hKeyLe : (powerFreeBoxCount F k lo hi : ℝ) ≤ #{x ∈ Icc lo hi | Good x} := by
    unfold powerFreeBoxCount
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst hGrowth9
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have hG0 : (#{x ∈ Icc lo hi | Good x} : ℝ) ≤
      (powerFreeBoxCount F k lo hi : ℝ) + largePrimeSquareBoxCount F z lo hi := by
    unfold powerFreeBoxCount largePrimeSquareBoxCount
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, hPairMem9⟩ := hx
    by_cases hpf : IsPowerFree k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra hNonzero
          push Not at hNonzero
          exact hpf ⟨h0, hNonzero⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst hGrowth9
        exact hPairMem9 p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have he : 2 * n * Q / X ^ (1 / ((a : ℝ) + 1)) ≤ 1 / (3 * ((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hLower2 (by positivity)]
    have hQLe16 : (Q : ℝ) ≤ 4 ^ (k * z) := by exact_mod_cast hQFourth
    have hMr : (M : ℝ) = 6 * n * ((b : ℝ) + 1) * 4 ^ (k * z) + 1 := by
      rw [hM]
      push_cast
      ring
    have hProdBound : (n : ℝ) * ((b : ℝ) + 1) * Q ≤ n * ((b : ℝ) + 1) * 4 ^ (k * z) :=
      mul_le_mul_of_nonneg_left hQLe16 (by positivity)
    nlinarith
  have hN : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have heBound2 := mul_le_mul_of_nonneg_right he hN
  have hD1 := mul_le_mul_of_nonneg_right hD.1 hN
  have hBoundD := mul_le_mul_of_nonneg_right hD.2 hN
  have hB := abs_le.1 hMainApp
  have hw : (#(Icc lo hi) : ℝ) / ((b : ℝ) + 1) =
      3 * (1 / (3 * ((b : ℝ) + 1)) * #(Icc lo hi)) := by
    field_simp
  rw [abs_le, hw]
  constructor <;> nlinarith

end ArithmeticResults.PolynomialSieveBounds
