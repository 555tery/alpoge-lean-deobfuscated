/- Reading edition
Defines height bounds for period specializations, hypersurfaces and logarithmic Jacobians,
together with the intermediate implications connecting these bounds.
-/

module
public import P.Vojta.Q.QuantitativeEliminationInterfaces
public import P.Vojta.L.LogarithmicMinorHeightBounds
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Arithmetic.E.EffectiveNullstellensatzStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open StatementData NumberField Height MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.importedCharts
open Fintype (card)

def periodSpecializationHeightBound (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : importedCharts.PeriodRepresentation P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → PairBounded2 g P T → PeriodRepresentationSized g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, Specialises2 P.x y →
      Exceptional2 (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def independentPeriodHeightBound : Prop :=
  periodSpecializationHeightBound (fun g => expTower 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def smoothHypersurfaceHeightBound : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded2 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        Bounded2 (expTower 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (expTower 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def tangentLogJacobianPlaceBound : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      IsTangentData ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional2 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, tangentLogMinor u v' (a w) ≠ 0) → (∀ w, tangentLogMinor u v' (b w) ≠ 0) →
        placeLogSum (tangentLogMinor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def hypersurfaceGradientHeightBound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded2 g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def containsBoundedQuotients (e : ℕ) (P : Pair) {F : Type} [Field F] (z : RationalPoint2 P.K F) : Prop :=
  ∀ f, QuotOfSize2 e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def specializationPointLifting : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → PairBounded2 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (G g) (y ∘ T) ∨
    ∃ z : RationalPoint2 P.K F, containsBoundedQuotients g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def pairEquationAndDerivativeBounds : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), PairBounded2 g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded2 ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (IsAdmissiblePair2 P T → (∀ u j, QuotOfSize2 g P.x u → QuotOfSize2 (G g) P.x (P.shiftDerivation j u)) ∧
    ∀ u, (∀ i, QuotOfSize2 g P.x (u i)) → QuotOfSize2 (G g) P.x (P.logJacobian2 u))

def periodLogJacobianReduction : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : importedCharts.PeriodRepresentation P m k f), f ≠ 0 → PairBounded2 g P T → IsAdmissiblePair2 P T → PeriodRepresentationSized g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, QuotOfSize2 (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, QuotOfSize2 g P.x (u a i)) ∧ (∀ a, P.logJacobian2 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), containsBoundedQuotients (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian2 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (infiniteIdx : Fin m → InfinitePlace F → Fin n) (finiteIdx : Fin m → FinitePlace F → Fin n),
        LocalChartBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian2 (u a)))
          (fun a i => z.val (u a i)) (IsBadFinitePlace P fun b => z.val (P.x b)) infiniteIdx finiteIdx

def specializedLogJacobianPlaceBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded2 g P T → IsAdmissiblePair2 P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize2 g P.x (u β i)) →
  (∀ β, P.logJacobian2 (u β) ≠ 0) → ∀ z : RationalPoint2 P.K ℚ, containsBoundedQuotients (G g) P z →
    (Exceptional2 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def tangentPlaceBoundReduction : Prop := ∀ E, hasLogMinorHeightBound E → tangentLogJacobianPlaceBound fun g => E ((g + 1) ^ 3) + 1
def gradientHeightFromTangentBounds : Prop := ∀ E G, Monotone G → SystemReduction G → tangentLogJacobianPlaceBound E →
  hypersurfaceGradientHeightBound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def homogeneousHeightFromNullstellensatz : Prop := HeightGrowth.EffectiveNullstellensatz → PolynomialSystemEstimate fun g => 2 ^ (10 * (g + 2) ^ 3)
def smoothHypersurfaceHeightReduction : Prop := GrowthIterationProperties → holdsAfterForwardStep SystemReduction → tangentPlaceBoundReduction → gradientHeightFromTangentBounds →
  (PolynomialSystemEstimate fun g => 2 ^ (10 * (g + 2) ^ 3)) → explicitLogMinorBound → smoothHypersurfaceHeightBound
def specializationLiftingReduction : Prop := ∀ a G G', ForwardStep a G G' → pairEquationAndDerivativeBounds G → boundedAlgebraicRelation a G → specializationPointLifting a G'
def periodJacobianForwardReduction : Prop := ∀ a G G', ForwardStep a G G' → pairEquationAndDerivativeBounds G → periodLogJacobianReduction G'
def specializedPlaceBoundReduction : Prop := ∀ E a G G', ForwardStep a G G' → pairEquationAndDerivativeBounds G → tangentLogJacobianPlaceBound E →
  specializedLogJacobianPlaceBound (fun g => E (2 * (g + 1) ^ 4)) G'
def admissiblePeriodHeightReduction : Prop := GrowthIterationProperties → HeightBoundFromLocalEstimates → TruncatedCountProperties → holdsAfterForwardStep pairEquationAndDerivativeBounds → holdsAfterForwardStep boundedLinearSolution →
  algebraicRelationFromLinearSolutions → specializationLiftingReduction → periodJacobianForwardReduction → specializedPlaceBoundReduction → tangentPlaceBoundReduction → explicitLogMinorBound →
  periodSpecializationHeightBound (fun g => expTower 3 (10 ^ 23 * (g + 1) ^ 60)) IsAdmissiblePair2
def removeAdmissibilityCondition : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → ∀ E q, periodSpecializationHeightBound E IsAdmissiblePair2 → periodSpecializationHeightBound E q

end ArithmeticCore.V.FourPointHypotheses
