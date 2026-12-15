/- Reading edition
Establishes the sized-denominator statement from ideal-based place approximations, using a
summed height bound for finitely many field elements and a constant d² times the index
cardinality.
-/

module
public import P.Arithmetic.L.LatticeConvolutionArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
open ArithmeticCore.V.QuotientClosure NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

namespace SizedDenominatorFromIdeal

theorem sum_height_le_card_mul2 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ (Fintype.card ζ : ℝ) * H := by
  calc ∑ i, ht (z i) ≤ ∑ _i : ζ, H := Finset.sum_le_sum fun i _ => hz i
    _ = (Fintype.card ζ : ℝ) * H := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end SizedDenominatorFromIdeal

theorem sized_denominator_from_ideal_holds : SizedDenominatorFromIdeal := by
  intro hInput ideal d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ, ?_⟩
  intro F _ _ hd z H _ hz t ht2
  obtain ⟨I, hI, hden, hnorm, -⟩ := ideal F ζ z
  have hle : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    calc Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := hnorm
      _ ≤ (finrank ℚ F : ℝ) ^ 2 * ((Fintype.card ζ : ℝ) * H) :=
        mul_le_mul_of_nonneg_left (SizedDenominatorFromIdeal.sum_height_le_card_mul2 z H hz) (by positivity)
      _ = (d : ℝ) ^ 2 * Fintype.card ζ * H := by rw [hd]; ring
      _ ≤ _ := ht2
  obtain ⟨u, hu, hu0, hsize⟩ := hInput F I hI t hle
  refine ⟨u, hu0, hden u hu, fun v => ?_⟩
  have h := hsize v
  rwa [hd] at h

end ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
