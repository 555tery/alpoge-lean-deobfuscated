/- Reading edition
Defines universal polynomial solutions with a normalized periodic orbit and states general
type, rationality, existence and coefficient density properties for different period
ranges.
-/

import P.Vojta.G.GeneralTypeDegeneracyStatements
import P.AdditionalResults.P.ProjectivePreperiodicPointBound

noncomputable section

open Polynomial Function

namespace ArithmeticCore.DiscreteRankOneValuation

open ArithmeticCore.V.SchemeSetting2

structure IsGenericNormalizedPeriodicPolynomial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]) : Prop where
  deg : f.natDegree = d
  period : minimalPeriod (fun z => f.eval z) 0 = n
  one : f.eval 0 = 1
  gen : IntermediateField.adjoin k (Set.range f.coeff) = ⊤
  dim : HasTrdeg2 k K (d - 1)

def GeneralType2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  3 ≤ d → d + 2 ≤ n → IsGenericNormalizedPeriodicPolynomial k d n f → IsGeneralType2 k K (d - 1)

def NormalizedCycleFieldIsPurelyTranscendental : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K]
    [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ n → n ≤ d + 1 → IsGenericNormalizedPeriodicPolynomial k d n f →
    ∃ s : Fin (d - 1) → K, AlgebraicIndependent k s ∧ IntermediateField.adjoin k (Set.range s) = ⊤

def Exists : Prop := ∀ (k : Type) [Field k] [CharZero k] (d n : ℕ), 2 ≤ d → 2 ≤ n →
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (f : K[X]), IsGenericNormalizedPeriodicPolynomial k d n f

def LongPeriodCoefficientNonDensity : Prop := ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    d + 2 ≤ minimalPeriod (fun z => f.eval z) x → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

def ShortPeriodCoefficientDensity : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 1 ≤ n → n ≤ d + 1 →
  ∀ Ψ : MvPolynomial (Fin (d + 1)) F, (∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0) → 2 ≤ d → Ψ = 0

end ArithmeticCore.DiscreteRankOneValuation
