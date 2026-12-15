/- Reading edition
Computes valuations of nonzero natural, integer and rational casts above q and identifies
the valuation threshold for rationals with a lower bound on their q-adic order.
-/

module
public import P.Arithmetic.G.GaloisOrbitInterpolationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

theorem valuation_nat_cast_eq_one_of_coprime2 {w : pairConsistencyIndicator L} {q c : ℕ} (hw : Over w q) (hc : Nat.Coprime q c) :
    w.valuation L (c : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) c, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
  push_cast at h'
  have hBase4 : (1 : 𝓞 L) ∈ w.asIdeal :=
    h' ▸ add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hBase4)

theorem valuation_natCast_eq_pow_padicValNat {w : pairConsistencyIndicator L} {q m : ℕ} (hw : Over w q) (hm : m ≠ 0) :
    w.valuation L (m : L) = w.valuation L (q : L) ^ padicValNat q m := by
  have e := Nat.ordProj_mul_ordCompl_eq_self m q
  have hc := Nat.coprime_ordCompl hw.1 hm
  rw [Nat.factorization_def m hw.1] at e hc
  conv_lhs => rw [← e]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, valuation_nat_cast_eq_one_of_coprime2 hw hc, mul_one]

theorem valuation_intCast_eq_pow_padicValInt {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {n : ℤ} (hn : n ≠ 0) :
    w.valuation L (n : L) = w.valuation L (q : L) ^ padicValInt q n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hk : k ≠ 0 := by rintro rfl; simp at hn
    simpa [padicValInt] using valuation_natCast_eq_pow_padicValNat hw hk
  · have hk : k ≠ 0 := by rintro rfl; simp at hn
    simpa [padicValInt] using valuation_natCast_eq_pow_padicValNat hw hk

theorem valuation_ratCast_eq_pow_padicValRat {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {r : ℚ} (hr : r ≠ 0) :
    w.valuation L (r : L) = w.valuation L (q : L) ^ padicValRat q r := by
  have hqPos2 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hx0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 hqPos2
  rw [Rat.cast_def, map_div₀, valuation_intCast_eq_pow_padicValInt hw (Rat.num_ne_zero.2 hr),
    valuation_natCast_eq_pow_padicValNat hw r.den_nz, padicValRat, zpow_sub₀ hx0, zpow_natCast, zpow_natCast]

end ArithmeticCore.UniformSelection.Loc

open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Loc in
theorem ArithmeticCore.UniformSelection.Loc.valuation_bound_iff_padicVal :
    ArithmeticCore.UniformSelection.Loc.valuationBoundIffPadicVal := by
  unfold ArithmeticCore.UniformSelection.Loc.valuationBoundIffPadicVal ArithmeticCore.UniformSelection.Loc.ValuationAtMostPow
  intro L _ _ w q N r hw hr
  have hqPos2 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hx0 : 0 < w.valuation L (q : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hqPos2)
  have hx1 : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q]
    exact (w.valuation_lt_one_iff_mem (q : 𝓞 L)).2 hw.2
  rw [valuation_ratCast_eq_pow_padicValRat hw hr, map_zpow₀, zpow_le_zpow_iff_right_of_lt_one₀ hx0 hx1]
