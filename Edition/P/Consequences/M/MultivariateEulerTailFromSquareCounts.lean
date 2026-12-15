/- Reading edition
Converts a uniform bound on the proportion of polynomial values divisible by large prime
squares into a bound on the multivariate Euler product truncation error.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements
public import P.Consequences.P.PeriodicPredicateCountsInIntegerBoxes
public import P.Consequences.C.ChineseRemainderPowerFreeCubeCounts

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset

variable {n : ℕ}

private lemma card_residue_cube2 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma multivariate_root_count_le (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    residueBoxRootCount F q ≤ q ^ n := by
  unfold residueBoxRootCount
  rw [← card_residue_cube2 q]
  exact card_filter_le _ _

private lemma multivariate_local_factor_nonneg (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ localPowerFreeDensity2 F k p := by
  unfold localPowerFreeDensity2
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (residueBoxRootCount F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := multivariate_root_count_le F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma multivariate_partial_product_nonneg (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ partialLocalDensityProduct F k z :=
  prod_nonneg fun _ hp => multivariate_local_factor_nonneg F k (mem_filter.1 hp).2

private lemma dvd_eval_sub_of_coord_congruent (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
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

private lemma dvd_eval_sub_single_shift (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply dvd_eval_sub_of_coord_congruent
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def primePowerModulus (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma prime_power_modulus_pos (k w : ℕ) : 0 < primePowerModulus k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def avoidsSmallPrimePowers (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma small_prime_box_count_error (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (hValid2 : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | avoidsSmallPrimePowers F k w x} : ℝ) -
        partialLocalDensityProduct F k w * #(Icc a b)| ≤
      2 * n * primePowerModulus k w / L * #(Icc a b) := by
  have hQPos := prime_power_modulus_pos k w
  have hPeriodic11 : ∀ (x : Fin n → ℤ) (i : Fin n),
      avoidsSmallPrimePowers F k w (x + Pi.single i (primePowerModulus k w : ℤ)) ↔
        avoidsSmallPrimePowers F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (dvd_eval_sub_single_shift F (primePowerModulus k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (primePowerModulus k w : ℤ) - 1) |
      avoidsSmallPrimePowers F k w x} : ℝ) =
      (primePowerModulus k w : ℝ) ^ n * partialLocalDensityProduct F k w := by
    unfold avoidsSmallPrimePowers primePowerModulus
    convert power_free_cube_count_eq_product n F k w
  have hQAux6 : (0 : ℝ) < (primePowerModulus k w : ℝ) ^ n := pow_pos (by exact_mod_cast hQPos) n
  have hMainApp := periodic_box_count_bound n _ _ hQPos hPeriodic11 a b L hL hValid2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ hQAux6.ne', mul_comm (#(Icc a b) : ℝ)] at hMainApp
  exact hMainApp

open scoped Classical in
private lemma small_prime_count_le_add_large_squares (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | avoidsSmallPrimePowers F k z x} ≤
      #{x ∈ Icc a b | avoidsSmallPrimePowers F k w x} + largePrimeSquareBoxCount F z a b := by
  unfold largePrimeSquareBoxCount
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : avoidsSmallPrimePowers F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold avoidsSmallPrimePowers at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨hAux3, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma valid_box_zero_to_nat {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    IsAdmissibleBox2 (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have hLBound2 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le hLBound2 hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma partial_product_sub_le_of_square_bound (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, IsAdmissibleBox2 X η lo hi →
      (largePrimeSquareBoxCount F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    partialLocalDensityProduct F k z - partialLocalDensityProduct F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := partialLocalDensityProduct F k z - partialLocalDensityProduct F k w - δ with hsEq2
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * primePowerModulus k z + 2 * n * primePowerModulus k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have hLBound2 : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hXLocal : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have hLocAux : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have hLower2 : (0 : ℝ) < L := by linarith
  have hLogN : 1 ≤ L := by exact_mod_cast hLBound2.le
  have hValid2 : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have hAProp := abs_le.1 (small_prime_box_count_error F k z 0 (fun _ => (L : ℤ)) L hLower2 hValid2)
  have hUpper4 := abs_le.1 (small_prime_box_count_error F k w 0 (fun _ => (L : ℤ)) L hLower2 hValid2)
  have hTLe4 := hT L hXLocal 0 (fun _ => (L : ℤ)) (valid_box_zero_to_nat hLogN hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | avoidsSmallPrimePowers F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | avoidsSmallPrimePowers F k w x} +
        largePrimeSquareBoxCount F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast small_prime_count_le_add_large_squares F hk 0 (fun _ => (L : ℤ))
  have hNPos : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have hAux : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * primePowerModulus k z / L * N + 2 * n * primePowerModulus k w / L * N := by
      rw [hM]
      ring
    rw [e, hsEq2]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right hAux hNPos
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 hLocAux
  have h3 : M / L < ε := (div_lt_iff₀ hLower2).2 (by linarith)
  linarith

theorem euler_tail_of_large_square_bound : EulerProductErrorFromSquareTail := by
  intro n F k z δ η X₁ hk _ hEtaLe hT
  have hbdd : BddBelow (Set.range fun w => partialLocalDensityProduct F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact multivariate_partial_product_nonneg F k w⟩
  have hLow4 : partialLocalDensityProduct F k z - δ ≤ powerFreeBoxDensity F k := by
    unfold powerFreeBoxDensity
    refine le_ciInf fun w => ?_
    have h := partial_product_sub_le_of_square_bound F (w := w) hk hEtaLe hT
    linarith
  have hInd2 : powerFreeBoxDensity F k ≤ partialLocalDensityProduct F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end ArithmeticResults.PolynomialSieveBounds
