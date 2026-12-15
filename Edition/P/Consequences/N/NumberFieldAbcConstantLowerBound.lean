/- Reading edition
Evaluates the number field abc inequality at −1 and bounds its logarithmic radical by log
2 to obtain B ≥ −log 2.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences
public import P.Consequences.I.IntegerSupportLogBoundProof

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private theorem logarithmic_radical_neg_one_le_log_two (F : Type) [Field F] [NumberField F] (hP : IntegerSupportLogBound) :
    logarithmicRadical2 (-1 : F) ≤ log 2 := by
  have hLevelSet : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F ((-1 : F) - 1) ≠ 1) ↔ ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro v
    have h1 : v.valuation F (-1 : F) = 1 := by simp
    have h2 : v.valuation F ((-1 : F) - 1) = v.valuation F (((2 : ℕ) : 𝓞 F) : F) := by
      rw [show (-1 : F) - 1 = -(((2 : ℕ) : 𝓞 F) : F) by simp; norm_num; rfl, Valuation.map_neg]
    rw [h2, h1]
    have hle := HeightOneSpectrum.valuation_le_one (K := F) v ((2 : ℕ) : 𝓞 F)
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    constructor
    · rintro (h | h)
      · exact absurd rfl h
      · exact lt_of_le_of_ne hle h
    · exact fun h => Or.inr h.ne
  have h := hP F 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h ⊢
  unfold logarithmicRadical2
  convert h using 2
  refine finsum_congr fun v => ?_
  have := hLevelSet v
  simp only [Nat.cast_ofNat] at this
  rw [propext this]

theorem abc_constant_lower_bound : AbcConstantLowerBound := by
  intro F _ _ δ B hδ hPrelim4
  have hNeZero : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by push_cast; linear_combination -h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  have hh := hPrelim4 (-1) hNeZero hne1
  have hHeight : ht (-1 : F) = 0 := by
    simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]
  have hn := logarithmic_radical_neg_one_le_log_two F integer_support_log_bound
  rw [hHeight] at hh
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have : 0 ≤ logarithmicRadical2 (-1 : F) + B := nonneg_of_mul_nonneg_right hh hpos
  linarith

end ArithmeticResults
