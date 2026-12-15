/- Reading edition
Defines logarithmic tensor powers of differential forms and formulates closedness,
algebraic dependence of coefficient ratios and criteria excluding families with
independent ratios.
-/

import P.Arithmetic.W.WeightedHyperbolicityDefinitions

noncomputable section

open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.PluriformRegularity

namespace ArithmeticCore.imports

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def wedgeSum (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • wedgeD2 L p (y a)

def IsLogForm2 (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = wedgeSum L (fun a => c a / ∏ i, y a i) y

def isLogPluriForm (O : ValuationSubring K) (η : PluriForm2 L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => wedgeD2 L p (y a e) : PluriForm2 L K p m)

def scaledTensorPower (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : PluriForm2 L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : PluriForm2 L K p m)

def hasAdaptedIndependentPowers {X : ImportedModel L K} (Δ : WeightedEquationSystem X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 L p m (fun i => scaledTensorPower m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.chart2 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), IsNormalCrossingsChart Δ b q z ι ∧ HasWeightedExpansion Δ (X.localRing2 b q) z ι (scaledTensorPower m ω (f i))

def globalLogFormClosedness : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (ImportedModel L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → IsLogForm2 O (wedgeSum L c y)) →
    ∑ a, wedgeD2 L (p + 1) (Fin.cons (c a) (y a)) = 0

def logPowerRatioDependence : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (ImportedModel L K) → scaledTensorPower m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → isLogPluriForm O (scaledTensorPower m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def DifferentialFormCriterion : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (ImportedModel L K) → IndependentRatios2 L p m (fun i => scaledTensorPower m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → isLogPluriForm O (scaledTensorPower m ω (f i))) →
    ∃ a : K, ω = a • wedgeD2 L p fun i => f i.succ / f 0

def divisorCriterionByIndependentPowers : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (n : ℕ), IsAdmissibleSystem Δ n →
    (NoWeightedBigSubfields Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), hasAdaptedIndependentPowers Δ n m ω f)

def smoothCriterionByIndependentPowers : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ImportedModel L K),
  IsSmoothModel X → (NoBigFormSubfields L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios2 L p m (fun i => scaledTensorPower m ω (f i)) ∧ ∀ i b q, IsRegularOn2 L p m (X.localRing2 b q) (scaledTensorPower m ω (f i)))

end ArithmeticCore.imports
