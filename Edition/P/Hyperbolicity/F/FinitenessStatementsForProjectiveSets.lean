/- Reading edition
Defines finiteness of rational points on projective zero sets lacking entire curves, or
off a hyperbolic exceptional locus, and reductions of these to tail, component and
valuative inputs.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms
import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2

def finitenessNoEntireCurve : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  NoEntireCurve2 {y : ComplexVec N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def finitenessHyperbolicModulo : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  importedHyperbolicModulo {y : ComplexVec N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def noEntireCurveFinitenessReduction : Prop :=
  ImportedLogarithmicSpecialAck.FiniteOpenPointsOfValuativeForms → InfiniteProjectiveSubsetExtraction → ValuativeFormsOfConstantCurves → finitenessNoEntireCurve

def hyperbolicModuloFinitenessReduction : Prop := ImportedLogarithmicSpecialAck.FiniteOpenPointsOfValuativeForms → InfiniteProjectiveSubsetExtraction → ValuativeFormsOfChainSeparation → finitenessHyperbolicModulo

end ArithmeticCore.Hyperbolic2
