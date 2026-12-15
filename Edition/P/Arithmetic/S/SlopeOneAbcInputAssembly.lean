/- Reading edition
Packages the binary and arithmetic reductions and combines them with approximation,
auxiliary polynomial and projective bound hypotheses to derive a slope one abc family.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.Arithmetic.E.ExplicitAbcAssembly

namespace ArithmeticCore.Flat.One
open ArithmeticCore.NumberFields ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

structure AuxiliaryParameterEstimates : Prop where
  line : LinearCombinationReduction
  extend : WittExtensionCompatibility
  first : MainStepReduction
  second : EliminationStep
  values : BinaryValuesReduction
  formula : BinaryFormulaReduction
  laurent_embedding : RootConstraintExpansion
  base : BasePairReduction
  finite : FinitePlaceTripleReduction
  infinite : InfinitePlaceTripleReduction
  sums2 : LocalPlaceBounds
  cover : PeriodCoverReduction
  slope : SlopeOneReduction

theorem slope_one_abc_of_inputs (h : ExplicitAbcInputs) (s : AuxiliaryParameterEstimates) (hIndependent2 : ExplicitAbc.CongruencesFromIdealApproximation) (hc : fractionalIdealApproximation)
    (hb : fractionalIdealPlaceBounds) (hr : boundedIntegralRemainder) (cert : auxiliaryPolynomialFamilyExists 3 (rootAuxiliaryOffset 3) (certificateDepth 3) (certificateSizeBound 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → uniformGoodPrimeStatement (E n) n a (B n a)) :
    sourceSlopeOneWith discriminantCoefficient (fun t => constantFromBound (B (order (t + 1)) (7 * count2 (t + 1))) (certificateWeightBound (t + 1)) + discriminantCoefficient t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.hPowerJet h.mapColumn h.conductor) hb
  have form := s.formula (h.params2 element (h.arch hc) (h.place hb hr)) h.wittEvaluationIdentities
    (s.values h.ring (h.values h.ring (h.auxiliaryNumerator2 hc)) (h.auxiliaryNumerator2 hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (hIndependent2 hc)) (s.infinite hb) s.sums2 s.laurent_embedding cert) _
    (fun t => constantFromBound (B (order (t + 1)) (7 * count2 (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ count2 (t + 1) := le_max_of_le_left (by
        have : 0 < clippedFloor (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end ArithmeticCore.Flat.One
