/- Reading edition
Applies a general quotient height estimate to bound the specialized basis coordinates and
β coefficients divided by their common nonzero denominator.
-/

import P.Arithmetic.W.WittChainTransferStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
  ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open StatementData (ht)
open Fintype (card)

private theorem evalParamsVars_eq_aeval8 {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsVars c t P = aeval (Sum.elim c t) P := by
  simp [evalParamsVars, aeval_def, algebraMap_int_eq]

private theorem eval_params_vars_quotient_height_le {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : QuotientHeightBound G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (hIndexJ : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : Bounded2 g P) (hDenBounded2 : Bounded2 g D) (hD : evalParamsVars c t D ≠ 0) :
    ht (evalParamsVars c t P / evalParamsVars c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : ArithmeticCore.V.Vojta.QuotOfSize2 g (Sum.elim c t) (evalParamsVars c t P / evalParamsVars c t D) := by
    refine ⟨P, D, hP, hDenBounded2, ?_, ?_⟩
    · rwa [← evalParamsVars_eq_aeval8]
    · rw [← evalParamsVars_eq_aeval8, ← evalParamsVars_eq_aeval8, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have hJNonneg : (0 : ℝ) ≤ J := zero_le_one.trans hIndexJ
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hJNonneg
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) hJNonneg)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (evalParamsVars c t P / evalParamsVars c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem basis_quotient_height_bounds {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : IsBasis2 γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : QuotientHeightBound G) {g : ℕ} (hsize : 𝒜.Size2 g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (hIndexJ : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : evalParamsVars c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (evalParamsVars c t (𝒜.z j f i) / evalParamsVars c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨hDenBounded2, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => eval_params_vars_quotient_height_le quot hγ hι F J c t hIndexJ hc hct (hz j f i) hDenBounded2 hD,
    fun j f => eval_params_vars_quotient_height_le quot hγ hι F J c t hIndexJ hc hct (hβ j f) hDenBounded2 hD⟩

end ArithmeticCore.FixedDegree2
