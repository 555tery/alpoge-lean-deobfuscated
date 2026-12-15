/- Reading edition
Proves multiplicativity, power, sign and integrality properties of the logarithmic
valuation order at a place above q and relates it on rationals to the q-adic valuation
times the order of q.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Torsion6.NormalizedValuationOrder
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

private theorem order_mul20 (w : pairConsistencyIndicator L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    ord2 w (y * y') = ord2 w y + ord2 w y' := by
  unfold ord2
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem order_div10 (w : pairConsistencyIndicator L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    ord2 w (y / y') = ord2 w y - ord2 w y' := by
  have h := order_mul20 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem order_pow22 (w : pairConsistencyIndicator L) (y : L) (n : ℕ) : ord2 w (y ^ n) = n * ord2 w y := by
  unfold ord2
  rw [map_pow, WithZero.log_pow]
  ring

private theorem order_neg11 (w : pairConsistencyIndicator L) (y : L) : ord2 w (-y) = ord2 w y := by
  unfold ord2
  rw [Valuation.map_neg]

private theorem valuation_one_iff_order_zero_and_sign (w : pairConsistencyIndicator L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ ord2 w y) ∧ (w.valuation L y = 1 ↔ ord2 w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold ord2
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem order_prime_pos_of_over {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) : 0 < ord2 w (q : L) := by
  have hqNeZero4 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 := (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuation_one_iff_order_zero_and_sign w hqNeZero4
  have h1 := h.1.1 hlt.le
  have h2 : ord2 w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem order_nat_cast_eq_zero_of_not_dvd2 {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {m : ℕ} (hm : ¬ q ∣ m) :
    ord2 w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuation_one_iff_order_zero_and_sign w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem order_nat_cast_eq_padic_val_mul {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    ord2 w (n : L) = padicValNat q n * ord2 w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have hQNotDvdOrdCompl : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at hQNotDvdOrdCompl
    exact hQNotDvdOrdCompl (dvd_zero q)
  have hqNeZero4 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, order_mul20 w (pow_ne_zero _ hqNeZero4) hm0, order_pow22,
    order_nat_cast_eq_zero_of_not_dvd2 hw hQNotDvdOrdCompl, Nat.factorization_def n hw.1, add_zero]

private theorem order_int_cast_eq_padic_val_mul {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {m : ℤ} (hm : m ≠ 0) :
    ord2 w (m : L) = padicValInt q m * ord2 w (q : L) := by
  have key : ord2 w (m : L) = ord2 w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, order_neg11]
  rw [key, order_nat_cast_eq_padic_val_mul hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem order_rat_cast_eq_padic_val_mul {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {a : ℚ} (ha : a ≠ 0) :
    ord2 w (a : L) = padicValRat q a * ord2 w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, order_div10 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    order_int_cast_eq_padic_val_mul hw hnum, order_nat_cast_eq_padic_val_mul hw a.den_nz, padicValRat]
  ring

end ArithmeticCore.UniformSelection.Torsion6.NormalizedValuationOrder

namespace ArithmeticCore.UniformSelection.Torsion6
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core NormalizedValuationOrder

theorem normalized_order_laws2 : ArithmeticCore.UniformSelection.Approximation3.NormalizedOrderLaws := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < ord2 w (q : L) := Int.cast_pos.2 (order_prime_pos_of_over hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold normalizedValue2
    rw [order_rat_cast_eq_padic_val_mul hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold normalizedValue2
    rw [order_mul20 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_one_iff_order_zero_and_sign w hy
    unfold normalizedValue2
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end ArithmeticCore.UniformSelection.Torsion6
