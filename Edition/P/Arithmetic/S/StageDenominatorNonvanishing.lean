/- Reading edition
Evaluates section variables and triangular diagonal entries at stage representatives to
prove the common denominator is nonzero under the entry and Jacobian hypotheses.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace StageDenominatorNonvanishing

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_section_coordinate (c : γ → F) (z : SystemData2 s r φ F) (l : Fin s ⊕ Fin r) :
    evaluationHom2 c (tailCoords z) (coord2 (γ := γ) (φ := φ) l) = z.x l := by
  simp [evaluationHom2, coord2, tailCoords]

theorem eval_section_tangent_entry (c : γ → F) (z : SystemData2 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    evaluationHom2 c (tailCoords z) (tangentVariable (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [evaluationHom2, tangentVariable, tailCoords]

theorem eval_section_u (c : γ → F) (z : SystemData2 s r φ F) (a : Bool) :
    evaluationHom2 c (tailCoords z) (exists_uniform_multiplier_of_lifts (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [evaluationHom2, exists_uniform_multiplier_of_lifts, tailCoords]

theorem eval_section_v_true (c : γ → F) (z : SystemData2 s r φ F) :
    evaluationHom2 c (tailCoords z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [evaluationHom2, size, tailCoords]

theorem eval_formal_triangular_diagonal (c : γ → F) (z : SystemData2 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    evaluationHom2 c (tailCoords z) (triangular (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [evaluationHom2, triangular, tailCoords]

end StageDenominatorNonvanishing

open StageDenominatorNonvanishing in
theorem eval_stage_denominator_ne_zero : StageDenominatorNonvanishing := by
  intro hF hIndexJ s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU hJac
  rw [exists_shift_large_norm_denominator, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show stageFactorPoly P 𝓛 (.inl l) = coord2 l from rfl, eval_section_coordinate]
    exact hU.1 l
  · rw [show stageFactorPoly P 𝓛 (.inr (.inl a)) = exists_uniform_multiplier_of_lifts a from rfl, eval_section_u]
    exact (hU.2.1 a).1
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, eval_section_v_true]
    exact (hU.2.1 true).2
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inr (.inl j)))) = stageMinorDet P j from rfl,
      (hF s r φ 𝓛.γ F P c (tailCoords z) z fun l k => (eval_section_tangent_entry c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      triangular j f (i, i) from rfl, eval_formal_triangular_diagonal]
    exact (hU.2.2 j).2 f i
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = jacobianDetPoly 𝓛 from rfl,
      ← hIndexJ s r φ F 𝓛 c (tailCoords z)]
    simpa only [eval_section_coordinate] using hJac

end ArithmeticCore.FixedDegree2
