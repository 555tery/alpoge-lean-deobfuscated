/- Reading edition
Defines finiteness statements for normalized mixed powers and exceptional eighth-power
tuples, together with implications from discriminant bounds and uniform counting
estimates.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section
namespace ArithmeticCore.DiophantineExamples.Field
open NumberField IsDedekindDomain GaussNorm

def BasicProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | NondegenerateZeroSum s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def ExceptionalValuationFiniteness : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ NondegenerateZeroSum s ∧ (OctavicParametrization fun j =>
      algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite

def ExceptionalFinitenessOfDiscriminant : Prop := ∀ A, LinearDiscriminantPolynomialBound A → ExceptionalValuationFiniteness
def MixedPowerFinitenessReduction : Prop := ∀ e C G G' A, HeightBoundStatement2 e C G G' A →
    ExceptionalValuationFiniteness → BasicProperties

end ArithmeticCore.DiophantineExamples.Field
