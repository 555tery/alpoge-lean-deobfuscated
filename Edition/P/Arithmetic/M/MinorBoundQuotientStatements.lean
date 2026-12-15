/- Reading edition
States quotient minor height bounds, gradient height bounds for hypersurfaces, pair minor
bounds for derivations, and the reductions deriving hypersurface, specialised polynomial
and unit equation consequences from them.
-/

import P.Vojta.A.ArithmeticHeightReductionStatementsPart2
import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Arithmetic.P.PointBoundStageStatements
import P.Arithmetic.E.ExplicitTowerPointBounds

noncomputable section
namespace ArithmeticCore.PointBounds2
open MvPolynomial NumberField Module Height ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.NumberFields
open ArithmeticCore.NumberFields.Constants2
open StatementData (ht expTower)
open Fintype (card)

variable (E : ℕ → ℕ)

def QuotientMinorHeightBound : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      IsTangentData ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional2 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentLogMinor u v' (a w) ≠ 0) → (∀ w, tangentLogMinor u v' (b w) ≠ 0) →
        placeLogSum (tangentLogMinor u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * parameterBound4 (E g) F

def hypersurfaceGradientHeightBound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded2 g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * parameterBound4 (E g) F

def ExplicitPairHeightBound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : StatementData.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded2 g P T → IsAdmissiblePair2 P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize2 g P.x (u β i)) →
  (∀ β, P.logJacobian2 (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F),
    containsBoundedQuotients (G g) P z → (Exceptional2 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * parameterBound4 (E g) F

def QuotientReductionStatement : Prop := heightScaleProperties → ∀ E, TangentMinorHeightBound E → QuotientMinorHeightBound fun g => E ((g + 1) ^ 3) + 1
def gradientHeightFromTangentBounds : Prop := heightScaleProperties → ∀ E G, Monotone G → SystemReduction G → QuotientMinorHeightBound E →
  hypersurfaceGradientHeightBound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def ConductorConsequence : Prop := heightScaleProperties → GrowthIterationProperties → holdsAfterForwardStep SystemReduction → QuotientReductionStatement → gradientHeightFromTangentBounds →
  (PolynomialSystemEstimate fun g => 2 ^ (10 * (g + 2) ^ 3)) → ExplicitTangentAndRadicalBounds →
  ExplicitInequalities2.HomogeneousHypersurfaceHeightBound fun g => expTower 3 (10 ^ 26 * (g + 1) ^ 30)
def PairMinorBoundStatement : Prop := ∀ E a G G', ForwardStep a G G' → pairEquationAndDerivativeBounds G → QuotientMinorHeightBound E →
  ExplicitPairHeightBound (fun g => E (2 * (g + 1) ^ 4)) G'
def SpecialisedPolynomialReduction : Prop := heightScaleProperties → GrowthIterationProperties → importedCharts.HeightBoundFromLocalEstimates → importedCharts.TruncatedCountProperties → holdsAfterForwardStep pairEquationAndDerivativeBounds →
  holdsAfterForwardStep boundedLinearSolution → algebraicRelationFromLinearSolutions → specializationLiftingReduction → periodJacobianForwardReduction → PairMinorBoundStatement → QuotientReductionStatement → ExplicitTangentAndRadicalBounds →
  ExplicitInequalities2.SpecialisedPolynomialHeightBound fun g => expTower 3 (10 ^ 23 * (g + 1) ^ 60)
def ExplicitUnitEquationStatement : Prop := heightScaleProperties → QuotientReductionStatement → ExplicitTangentAndRadicalBounds → ExplicitInequalities2.TupleHeightConductorBound fun g => expTower 3 (10 ^ 26 * (g + 1) ^ 30)

end ArithmeticCore.PointBounds2
