/- Reading edition
Shows that coordinatewise congruence modulo the prescribed prime powers transfers
membership in a truncated constraint expression to the corresponding shifted polynomial
space.
-/

import P.PrimeSelection.U.UniformLengthBoundAssembly
import P.ExplicitBounds.T.TranslatedWeightGridExtension

namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (truncatedSpace translatedWeightAbove integerWittPoint indicatorWeight2 weightBelow)

theorem transferCongruentPoints : congruentPullback := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : ConstantTuple2.expressionSubmodule p dep ((1 - e) * N) y K ≤
      (exprSubmodule p dep N ((1 - e) * N)
        (((K.map (contractAtom e)).map (G.mapConstraint y')).map (of_radius_le e))).comap
        (truncatedSpace p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := ArithBounds.PrimeDefectBounds.translated_weight_congruence p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p)
          (y' z)) (indicatorWeight2 T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ weightBelow p dep (PrimeFieldClosure2 p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end ArithmeticCore.PrimeBounds
