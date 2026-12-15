/- Reading edition
Constructs a derivation from a logarithmic Jacobian adjugate and identifies its
logarithmic derivative with the replacement ratio to transfer algebraic growth bounds.
-/

module
public import P.Arithmetic.L.LogJacobianRatioReductionStatements
import P.Vojta.V.ValuationAdaptedLogJacobian

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios

open ArithmeticCore.V ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.Main7

private def adjugateDerivation {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / logJacobianDet D τ) • D a

private theorem adjugate_derivation_div_eq_ratio {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : adjugateDerivation D τ b f / f = logJacobianRatio D τ b f :=
  adjugate_log_deriv_eq_det_ratio D τ b f

private theorem ratio_bound_iff_normalized_growth {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    RatioValuationBound O strict (logJacobianRatio D τ b f) f ↔ LogDerivBounded O strict (adjugateDerivation D τ b) f := by
  unfold RatioValuationBound LogDerivBounded
  rw [adjugate_derivation_div_eq_ratio]

theorem ratio_bound_of_derivative_growth : RatioBoundOfDerivativeGrowth := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (adjugateDerivation D τ b)
    (fun f hf' hFrameEstimate => (ratio_bound_iff_normalized_growth O strict D τ b f).1 (hf f hf' hFrameEstimate)) x hx hxs
  exact (ratio_bound_iff_normalized_growth O strict D τ b x).2 h

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
