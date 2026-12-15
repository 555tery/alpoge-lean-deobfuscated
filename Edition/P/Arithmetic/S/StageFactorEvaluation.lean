/- Reading edition
Shows evaluating stage factor polynomials at parameters and variables recovers the
corresponding entries of the stage matrices, and that evaluated stage determinants equal
determinants of the reindexed stage submatrices.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

namespace StageFactorEvaluation

theorem eval_stage_factor_entry {s r : ℕ} {φ γ R : Type} [CommRing R] (P : Wiring s r φ) (c : γ → R)
    (x : SectionInputIndex s r φ → R) (z : SystemData2 s r φ R)
    (hν : ∀ l k, z.ν l k = evaluationHom2 c x (tangentVariable l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    evaluationHom2 c x (P.eventual_base_mem (genericRepresentatives (γ := γ)) j l k) = P.eventual_base_mem z j l k := by
  unfold Wiring.eventual_base_mem
  split_ifs <;> simp [genericRepresentatives, hν]

end StageFactorEvaluation

theorem stage_factor_and_det_evaluation : StageFactorEvaluation := by
  intro s r φ γ R _ P c x z hν
  refine ⟨StageFactorEvaluation.eval_stage_factor_entry P c x z hν, fun j => ?_⟩
  rw [stageMinorDet, RingHom.map_det]
  congr 1
  ext a b
  simp [StageFactorEvaluation.eval_stage_factor_entry P c x z hν]

end ArithmeticCore.FixedDegree2
