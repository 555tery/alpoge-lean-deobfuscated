/- Reading edition
Shows that normalized orders summed over Galois conjugates give the p-adic valuation of
the norm, and with the archimedean analogue proves the averaged product formula vanishes
for nonzero elements.
-/

module
public import P.Arithmetic.G.GaloisProductFormulaViaNorms
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses
public import P.Arithmetic.P.PadicLogarithmSums

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

namespace ProductFormulaProof

variable {L : Type} [Field L] [NumberField L]

theorem valuation_order_mul (w : pairConsistencyIndicator L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : ord2 w (a * b) = ord2 w a + ord2 w b := by
  unfold ord2
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem valuation_order_prod2 {ι : Type} (w : pairConsistencyIndicator L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    ord2 w (∏ i ∈ s, f i) = ∑ i ∈ s, ord2 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord2]
  | insert a s has_transfer ih =>
    rw [Finset.prod_insert has_transfer, Finset.sum_insert has_transfer,
      valuation_order_mul w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem valuation_nat_cast_eq_zero_of_not_dvd {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    ord2 w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have hValuationNatOne : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [ord2, hValuationNatOne]

theorem valuation_nat_cast_eq_padic_val_mul {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    ord2 w (n : L) = padicValNat q n * ord2 w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have hqNeZero4 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hValPow : ord2 w ((q : L) ^ k) = k * ord2 w (q : L) := by
    unfold ord2
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, valuation_order_mul w (pow_ne_zero k hqNeZero4) (Nat.cast_ne_zero.2 hm0), hValPow,
    valuation_nat_cast_eq_zero_of_not_dvd hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem valuation_rat_cast_eq_padic_val_mul {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    ord2 w (r : L) = padicValRat q r * ord2 w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : ord2 w (r.num : L) = ord2 w (r.num.natAbs : L) := by
    unfold ord2
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have hValRat : ord2 w (r : L) = ord2 w (r.num : L) - ord2 w (r.den : L) := by
    rw [Rat.cast_def]
    unfold ord2
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [hValRat, habs, valuation_nat_cast_eq_padic_val_mul hq hnum, valuation_nat_cast_eq_padic_val_mul hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem valuation_prime_ne_zero2 {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) : ord2 w (q : L) ≠ 0 := by
  have hqNeZero4 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have hLogLt := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hqNeZero4) one_ne_zero).2 hlt
  rw [WithZero.log_one] at hLogLt
  unfold ord2
  omega

variable [IsGalois ℚ L]

theorem finsum_normOrder_conj_eq_padicValRat_norm {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, normalizedValue2 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, ord2 w (g y) = padicValRat q (Algebra.norm ℚ y) * ord2 w (q : L) := by
    rw [← valuation_order_prod2 w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, valuation_rat_cast_eq_padic_val_mul hq hN]
  have hValNe : (ord2 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (valuation_prime_ne_zero2 hq)
  rw [finsum_eq_sum_of_fintype]
  unfold normalizedValue2
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ hValNe]

theorem sum_normalized_valuations_eq_log_abs_norm (w : Nat.Primes → pairConsistencyIndicator L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, normalizedValue2 (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hSumLog : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, normalizedValue2 (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, finsum_normOrder_conj_eq_padicValRat_norm (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (HasSmallRelation3.PadicLogSum.finite_padicValRat_ne_zero hN).subset fun q hq h => hq (by simp [h])
  have hsum := (HasSmallRelation3.PadicLogSum.hasSum_padicValRat_log hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr hSumLog, hsum]

theorem finsum_neg_log_conj_eq_neg_log_norm (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end ProductFormulaProof

open ProductFormulaProof in
theorem product_formula_holds : GaloisAverageProductFormula := by
  intro L _ _ _ w τ y hw hy
  unfold galoisLocalAverage
  simp only [id]
  rw [sum_normalized_valuations_eq_log_abs_norm w hw hy, finsum_neg_log_conj_eq_neg_log_norm τ hy, add_neg_cancel, zero_div]

end ArithmeticCore.UniformSelection.PolyNorms
