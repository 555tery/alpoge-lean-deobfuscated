/- Reading edition
Proves that lowering the minimum weight and raising the maximum weight preserve the stated
Witt polynomial bound by monotonicity of the underlying submodules.
-/

import P.Arithmetic.S.StageChainsAndWittSegmentTransfer

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex squareThickening)

namespace WeightBoundRelaxation

private theorem weightAtLeast_antitone {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    weightAtLeast p dep K 1 t ≤ weightAtLeast p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem weightAtMost_mono2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    weightAtMost p dep K 1 k ≤ weightAtMost p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem weightBound_mono (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) :
    squareThickening p K n t k r ≤ squareThickening p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (weightAtLeast_antitone ht) (weightAtMost_mono2 (by exact_mod_cast hk)))

end WeightBoundRelaxation

open WeightBoundRelaxation in
theorem weight_bound_relax : WeightBoundRelaxation := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (weightBound_mono p K (m + 1) (by exact_mod_cast hθ) hk _)
    (weightAtMost_mono2 (by exact_mod_cast hk)) hQ⟩

end ArithmeticCore.FixedDegree2
