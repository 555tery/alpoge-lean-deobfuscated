/- Reading edition
Combines frame independence of the squared norm with a lower bound from local pairings
minus degree to derive the exact input row estimate.
-/

import P.NumberFields.R.RowGramBoundByPairSupportReductionPart2
import P.NumberFields.F.FramePreservationUnderPairedRowShearsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace ExactRowBoundOfWitness

theorem gram_self_eq_norm_sq_of_frame {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ} (hR : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → SampleDomain → ZMod (p ^ n)} (hDataZ : Uniform2 (fun ω α => Z α ω)) {w w' : Matrix σ A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (hw' : IsFrame2 w') (a : σ × Fin n → ℝ≥0) :
    pairing2 (ξ Z w' a) (ξ Z w' a) = norm2 (ξ Z w a) ^ 2 := by
  rw [← inner_self, hR.gram Z w' a a hDataZ hw', hR.gram Z w a a hDataZ hw]

theorem sum_pairings_sub_degree_le_gram {p : ℕ} [Fact p.Prime] (W : PrimeCoordinates.ResidueClosureModel p) {k : ℕ}
    {N : Fin k → OnePoint (PrimeCoordinates.PrimeFieldClosure p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M) (hc : c.HasFiniteDegree2) (s : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) :
    ∑ v, c.localPairing (N v) (u v) - c.degree4 ≤ pairing2 (perfectFieldFiltration p N u s) (c.eval2 s) := by
  classical
  have hle := (PrimeCoordinates.projective_limit_condition p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [LocalModels.ProjectiveFiltration.filtrationScore, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hGradedEq := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber c (PrimeCoordinates.projectiveLimit p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [PrimeCoordinates.generic_fiber_projective_limit] at hGradedEq
  unfold perfectFieldFiltration
  rw [inner_comm]
  linarith

end ExactRowBoundOfWitness

open ExactRowBoundOfWitness in
theorem exact_row_bound_of_witness : ExactRowBoundOfWitness := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hDataZ hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hDataZ hw hinj hI hN hs
  have hK : Function.Injective (fun v => residueProjectivePoint (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_pairings_sub_degree_le_gram W hK (fun v => ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) c hc.fin (wittResiduePoint s)
  rw [hc.fib] at key
  have hDeg := hc.deg
  simp only [gram_self_eq_norm_sq_of_frame hR hDataZ hw (SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hDeg
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
