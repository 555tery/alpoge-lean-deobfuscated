/- Reading edition
Establishes nonnegativity of the combined curve data height and combines a uniform height
bound with a discriminant estimate for the height recursion.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements
import P.NumberFields.H.HeightRecursionDiscriminantEstimate

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

section
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg4 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem curve_data_height_nonneg (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) :
    0 ≤ inputHeight G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ multivariateCoeffHeightSum P := fun P =>
    Finset.sum_nonneg fun _ _ => ht_nonneg4 _
  have hGNonneg : 0 ≤ nestedCoeffHeightSum G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold inputHeight
  linarith [ht_nonneg4 α, ht_nonneg4 β, hP0 lam]

end

theorem assemble_discriminant_height_bound : discriminantHeightReduction := by
  intro B hT hB a N d F _ _ _ G α β lam hData6 s t hs
  have h1 := hB a N F G α β lam hData6 s t hs
  have h2 := hT (B a N) F
  have h0 := curve_data_height_nonneg G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold inputHeight at h1 h3
  linarith

end ArithmeticCore.NumberFields
