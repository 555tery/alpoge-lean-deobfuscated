/- Reading edition
Uses the assumed existence of a form to convert an equality of scaled top exterior
differentials into a scalar identity involving a Jacobian determinant.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
open ArithmeticCore.Complete2 ArithmeticCore.V.SchemeSetting2

theorem scalar_eq_mul_jacobian_of_wedge_eq (hFE : DetPairingExists) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (hDerivDelta : ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * jacobianDet4 (fun j => shiftDerivation j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank shiftDerivation
  have hτ : (Matrix.of fun i j => shiftDerivation j (τ i)).det = 1 := by
    have hMatrixOne : (Matrix.of fun i j => shiftDerivation j (τ i)) = 1 := by
      ext i j
      simp [hDerivDelta, Matrix.one_apply]
    rw [hMatrixOne, Matrix.det_one]
  have hE2 := congrArg E h
  simp only [map_smul, smul_eq_mul] at hE2
  rw [hE τ, hE y, hτ, mul_one] at hE2
  simpa [jacobianDet4, mul_assoc] using hE2

end ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
