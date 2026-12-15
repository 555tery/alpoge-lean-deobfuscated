/- Reading edition
Shows that enlarging the counting threshold and error preserves the fibre estimate and
proves monotonicity for two choices of discriminant error.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

private lemma dense_range_of_le {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {N N' : ℕ} {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (h : HasDenseRange N' T) (hN : N ≤ N') : HasDenseRange N T :=
  fun H hH hd => h H hH (hd.trans hN)

private lemma fibre_error_bound_mono {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [NumberField F] {z : Z → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {E E' : ℝ} (h : CorrectedPlaceLogSumBound z x v E)
    (hE : E ≤ E') : CorrectedPlaceLogSumBound z x v E' :=
  fun a b ha hb => (h a b ha hb).trans hE

private lemma log_abs_discr_nonneg14 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma fibre_estimate_mono {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (h : DenseRelativeHeightBound N Q err) (hN : ∀ g, N g ≤ N' g)
    (he : ∀ g (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ err' g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) :
    DenseRelativeHeightBound N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hc hρ F _ _ hQ z T hT hD
  obtain ⟨p, hp, hs⟩ := h g Z σ ν ρ hc hρ F hQ z T hT (dense_range_of_le hD (hN g))
  exact ⟨p, hp, fibre_error_bound_mono hs (by linarith [he g F hQ])⟩

theorem linear_discr_fibre_estimate_mono {G G' : ℕ → ℕ} (h : UnrestrictedDenseHeightBound G) (hG : ∀ b,
    G b ≤ G' b) : UnrestrictedDenseHeightBound G' := by
  refine fibre_estimate_mono h hG fun g F _ _ _ => ?_
  have hL := log_abs_discr_nonneg14 F
  have hc : (G (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hG _
  exact mul_le_mul_of_nonneg_right hc (by linarith)

theorem scaled_discr_fibre_estimate_mono {G G' : ℕ → ℕ} (h : BoundedDegreeDenseHeightBound G) (hG : ∀ b, G b ≤ G' b) :
    BoundedDegreeDenseHeightBound G' := by
  refine fibre_estimate_mono h hG fun g F _ _ _ => ?_
  have hc : (G g : ℝ) ≤ G' g := by exact_mod_cast hG g
  linarith

end ArithmeticResults.Integral
