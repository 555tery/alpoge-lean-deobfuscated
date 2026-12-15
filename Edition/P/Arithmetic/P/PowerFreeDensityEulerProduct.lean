/- Reading edition
Combines multiplicativity and root count estimates to prove absolute convergence of the
Möbius density series and identify its sum with the product of local factors.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial Filter Topology

private def densityTerm (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k

private lemma root_count_le_modulus3 (f : ℤ[X]) (n : ℕ) : rootCountMod2 f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma corollary_root_count_eq (f : ℤ[X]) (n : ℕ) : ArithmeticResults.SquarefreeValues.rootCountMod f n = rootCountMod2 f n := rfl

private lemma density_term_zero (f : ℤ[X]) (k : ℕ) : densityTerm f k 0 = 0 := by
  simp [densityTerm]

private lemma density_term_one (f : ℤ[X]) (k : ℕ) : densityTerm f k 1 = 1 := by
  simp [densityTerm, rootCountMod2]

private lemma density_term_mul_of_coprime (hM : RootCountMultiplicative) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    densityTerm f k (m * n) = densityTerm f k m * densityTerm f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : rootCountMod2 f ((m * n) ^ k) = rootCountMod2 f (m ^ k) * rootCountMod2 f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [densityTerm, densityTerm, densityTerm, hμ, hρ]
  push_cast
  ring

private lemma tsum_density_term_prime_powers (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, densityTerm f k (p ^ e) = 1 - (rootCountMod2 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, densityTerm, rootCountMod2, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have hESq : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [densityTerm, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma ne_zero_of_separable_map {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma density_term_zero_of_constant (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : densityTerm f k d = 0 := by
  have hRealization : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : rootCountMod2 f (d ^ k) = 0 := by
    simp only [rootCountMod2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [hRealization, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [densityTerm, hρ]

private lemma norm_density_term_decay (hR : SquarefreePowerRootCountBound) (hO : PrimeFactorExponentialBound) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (hIndexWeightEq : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖densityTerm f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf hIndexWeightEq (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have hOneLeCPrime : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have hCPrimeNonneg : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [density_term_zero, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (rootCountMod2 f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (rootCountMod2 f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hPowBound8 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, densityTerm, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [densityTerm, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma summable_norm_density_term (hR : SquarefreePowerRootCountBound) (hO : PrimeFactorExponentialBound) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖densityTerm f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hIndexWeightEq
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [density_term_zero_of_constant f (by omega) (ne_zero_of_separable_map hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := norm_density_term_decay hR hO hf hIndexWeightEq hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma partial_product_eq_prod_prime_sums (f : ℤ[X]) (k z : ℕ) :
    ArithmeticResults.SquarefreeValues.truncatedLocalProduct f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ,
        densityTerm f k (p ^ e) := by
  unfold ArithmeticResults.SquarefreeValues.truncatedLocalProduct Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [tsum_density_term_prime_powers f k (Finset.mem_filter.mp hp).2, ArithmeticResults.SquarefreeValues.localDensity,
      corollary_root_count_eq]

private lemma local_factor_mem_unit_interval (f : ℤ[X]) (k p : ℕ) :
    0 ≤ ArithmeticResults.SquarefreeValues.localDensity f k p ∧ ArithmeticResults.SquarefreeValues.localDensity f k p ≤ 1 := by
  rw [ArithmeticResults.SquarefreeValues.localDensity, corollary_root_count_eq]
  have h : (rootCountMod2 f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast root_count_le_modulus3 f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (rootCountMod2 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma partial_local_product_antitone (f : ℤ[X]) (k : ℕ) :
    Antitone (ArithmeticResults.SquarefreeValues.truncatedLocalProduct f k) := by
  intro y z hyz
  unfold ArithmeticResults.SquarefreeValues.truncatedLocalProduct
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (local_factor_mem_unit_interval f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (local_factor_mem_unit_interval f k p).1) fun p _ => (local_factor_mem_unit_interval f k p).2)

theorem power_free_density_eq_euler_product (hM : RootCountMultiplicative) (hR : SquarefreePowerRootCountBound)
    (hO : PrimeFactorExponentialBound) : PowerFreeDensitySeriesIdentity := by
  intro f hf k hk
  have hfd : powerFreeDensitySeries f k = ∑' d : ℕ, densityTerm f k d := rfl
  have hlim : Tendsto (ArithmeticResults.SquarefreeValues.truncatedLocalProduct f k) atTop (𝓝 (powerFreeDensitySeries f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (density_term_one f k) (fun h => density_term_mul_of_coprime hM f k h)
      (summable_norm_density_term hR hO hf hk) (density_term_zero f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← partial_product_eq_prod_prime_sums] using h
  have hinf := tendsto_atTop_ciInf (partial_local_product_antitone f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (local_factor_mem_unit_interval f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end ArithmeticCore.PolynomialValues2
