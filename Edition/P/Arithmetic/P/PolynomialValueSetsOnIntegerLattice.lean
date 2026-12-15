/- Reading edition
Shows how a Jacobian estimate, an integral point count and a collection of reductions
imply four results about binary polynomial values and pairing. Sparsity counts distinct
rational values on ℤ² and requires a lower bound.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial2 : Type := MvPolynomial (Fin 2) ℚ

def ev (f : BinaryPolynomial2) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : BinaryPolynomial2) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def BinaryRangeNeNaturals : Prop := ∀ f : BinaryPolynomial2, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def sourceLandauFew (f : BinaryPolynomial2) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def sourceFewIfBelow : Prop := ∀ f : BinaryPolynomial2, BddBelow (Set.range (val f)) → sourceLandauFew f

def PairingUnique2 : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairing2 : Prop := ∀ f : BinaryPolynomial2, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def budget (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def BinaryJacobianDeterminantBound : Prop := ∀ (g₁ g₂ : BinaryPolynomial2) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial2) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * budget z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def IntegralPointBoundOffPolynomialCurves : Prop := ∀ (H : BinaryPolynomial2) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, budget z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def HasPowerSavingCount (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : BinaryPolynomial2) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def BoundedBelowOnSublattice (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def automorphismPointMap (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def HasLinearRayFamily (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (c₀ : ℚ), automorphismPointMap σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → automorphismPointMap σ (t, c) ∈ S

def IsCompositeOrQuadraticNorm (f : BinaryPolynomial2) : Prop := (∃ (P : ℚ[X]) (Q : BinaryPolynomial2), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : BinaryPolynomial2) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def HasQuadraticNormalForm (f : BinaryPolynomial2) : Prop := ∃ (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (c b : ℚ) (g : ℚ[X]), automorphismPointMap σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def SectorExceptionalCase (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) : Prop := HasLinearRayFamily f S ∨ IsCompositeOrQuadraticNorm f ∨ (HasQuadraticNormalForm f ∧ ¬ BoundedBelowOnSublattice f S)

def powerSector (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def curveNeighborhood (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def HoldsForPositiveParameters (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def ContainsVerticalConeTails (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def IsMaxWeight (f : BinaryPolynomial2) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def edgePolynomial (f : BinaryPolynomial2) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def edgeRootMultiplicity (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ) : ℕ := ((edgePolynomial f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def rootStrips (f : BinaryPolynomial2) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < edgeRootMultiplicity f lam μ a ∧ z ∈ curveNeighborhood lam a κ c}

def IsMonomialDominant (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def firstQuadrant : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def MixedPartialDerivativeBounds : Prop := ∀ (f : BinaryPolynomial2) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial2) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * budget z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def JacobianImpliesDerivBounds : Prop := BinaryJacobianDeterminantBound → MixedPartialDerivativeBounds

def PowerSavingClosure : Prop := ∀ f : BinaryPolynomial2, (∀ S S', S ⊆ S' → HasPowerSavingCount f S' → HasPowerSavingCount f S) ∧
  (∀ S S', HasPowerSavingCount f S → HasPowerSavingCount f S' → HasPowerSavingCount f (S ∪ S')) ∧
  ∀ A : ℚ, HasPowerSavingCount f {z | |z.1| ≤ A} ∧ HasPowerSavingCount f {z | |z.2| ≤ A}

def DyadicPowerSavingCriterion : Prop := ∀ (f H : BinaryPolynomial2) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → HasPowerSavingCount f S

def PolyDerivLowerCount : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def WeightedLeadingApprox : Prop := ∀ (g : BinaryPolynomial2) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (edgePolynomial g lam ν)| ≤ η * v ^ (ν : ℝ)

def RootDerivLowerBound : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ), IsMaxWeight f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - edgeRootMultiplicity f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[edgeRootMultiplicity f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - edgeRootMultiplicity f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[edgeRootMultiplicity f lam μ a] f)|

def ApproxImpliesDerivBound : Prop := WeightedLeadingApprox → RootDerivLowerBound

def OffRootDomination : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (κ A : ℝ), IsMaxWeight f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  IsMonomialDominant f (powerSector lam A c \ (powerSector lam κ c ∪ rootStrips f lam μ κ c))

def ApproxImpliesOffRoot : Prop := WeightedLeadingApprox → OffRootDomination

def NewtonPolygonStep : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ), IsMaxWeight f lam μ → 0 < lam →
  (∃ A : ℚ, HoldsForPositiveParameters (powerSector lam) fun S => IsMonomialDominant f (S ∩ {z | A < z.1})) ∨
  ∃ alpha2 μ' : ℚ, 0 < alpha2 ∧ alpha2 < lam ∧ IsMaxWeight f alpha2 μ' ∧
    (edgePolynomial f alpha2 μ').natDegree = (edgePolynomial f lam μ).natTrailingDegree ∧
    (edgePolynomial f alpha2 μ').natTrailingDegree < (edgePolynomial f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      IsMonomialDominant f (powerSector lam κ c \ (powerSector alpha2 κ' c ∪ rootStrips f alpha2 μ' κ' c))

def OffRootImpliesNewtonStep : Prop := OffRootDomination → NewtonPolygonStep

def MonomialDominancePowerSaving : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), IsMonomialDominant f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → HasPowerSavingCount f S

def QuadraticCaseTrichotomy : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → ContainsVerticalConeTails S →
  HasLinearRayFamily f S ∨ IsCompositeOrQuadraticNorm f ∨ f.degreeOf 0 ≤ 1

def BoundedBelowEvenMultiplicity : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a κ c : ℝ), IsMaxWeight f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  BoundedBelowOnSublattice f (curveNeighborhood lam a κ c) → Even (edgeRootMultiplicity f lam μ a)

def ApproxImpliesEvenMult : Prop := WeightedLeadingApprox → BoundedBelowEvenMultiplicity

def IrrationalLineCount : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def SmallEdgeMultiplicityPowerSaving : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ), IsMaxWeight f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ edgeRootMultiplicity f lam μ a → lam + edgeRootMultiplicity f lam μ a * (1 + lam) < μ → HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f)

def GenericRootAssembly : Prop := MixedPartialDerivativeBounds → DyadicPowerSavingCriterion → PolyDerivLowerCount → RootDerivLowerBound → SmallEdgeMultiplicityPowerSaving

def ExceptionalRootCases : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ), IsMaxWeight f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ edgeRootMultiplicity f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + edgeRootMultiplicity f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ edgeRootMultiplicity f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * edgeRootMultiplicity f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * edgeRootMultiplicity f lam μ a ∧ 2 ≤ edgeRootMultiplicity f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ edgeRootMultiplicity f lam μ a = 1 ∧ (edgePolynomial f lam μ).natTrailingDegree = 0)

def TwoThirdsCasePowerSaving : Prop := ∀ (f : BinaryPolynomial2) (a : ℝ), IsMaxWeight f (2 / 3) 4 → 0 < a → edgeRootMultiplicity f (2 / 3) 4 a = 2 →
  HoldsForPositiveParameters (curveNeighborhood (2 / 3) a) (HasPowerSavingCount f)

def TwoThirdsDerivForm : Prop := ∀ (f : BinaryPolynomial2) (a : ℝ), IsMaxWeight f (2 / 3) 4 → 0 < a → edgeRootMultiplicity f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : BinaryPolynomial2), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def TwoThirdsTripleSpread : Prop := ∀ (g : BinaryPolynomial2) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def TwoThirdsAssembly : Prop := MixedPartialDerivativeBounds → DyadicPowerSavingCriterion → PolyDerivLowerCount → RootDerivLowerBound → TwoThirdsDerivForm → TwoThirdsTripleSpread → TwoThirdsCasePowerSaving

def OddMultiplicityLineCase : Prop := ∀ (f : BinaryPolynomial2) (k : ℕ) (a : ℝ), IsMaxWeight f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → edgeRootMultiplicity f 1 (2 * k + 1) a = k →
  HoldsForPositiveParameters (curveNeighborhood 1 a) (HasPowerSavingCount f)

def OddCaseAssembly : Prop := MixedPartialDerivativeBounds → DyadicPowerSavingCriterion → RootDerivLowerBound → IrrationalLineCount → OddMultiplicityLineCase

def HasAsymmetricAffineNormalForm (f : BinaryPolynomial2) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def EvenCaseReduction : Prop := ∀ (f : BinaryPolynomial2) (k : ℕ) (a : ℝ), IsMaxWeight f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  edgeRootMultiplicity f 1 (2 * k) a = k → IsCompositeOrQuadraticNorm f ∨ ∃ b, HasAsymmetricAffineNormalForm f k a b

def EvenCaseHeightBounds : Prop := ∀ (f : BinaryPolynomial2) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → HasAsymmetricAffineNormalForm f k a b → ∃ (H : BinaryPolynomial2) (C : ℝ), H ≠ 0 ∧
  HoldsForPositiveParameters (curveNeighborhood 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def DerivBoundsImplyHeight : Prop := MixedPartialDerivativeBounds → EvenCaseHeightBounds

def QuadraticIrrationalEvenCase : Prop := ∀ (f : BinaryPolynomial2) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  HasAsymmetricAffineNormalForm f k a b → HoldsForPositiveParameters (curveNeighborhood 1 a) (HasPowerSavingCount f)

def EvenCaseSpacingBound : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def EvenCaseAssembly : Prop := MixedPartialDerivativeBounds → DyadicPowerSavingCriterion → IrrationalLineCount → EvenCaseHeightBounds → EvenCaseSpacingBound → QuadraticIrrationalEvenCase

def TrailingZeroQuadraticForm : Prop := ∀ (f : BinaryPolynomial2) (lam : ℚ), IsMaxWeight f lam 2 → 0 < lam → (edgePolynomial f lam 2).natTrailingDegree = 0 →
  HasQuadraticNormalForm f

def SwapPreservesSlice : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ), IsMaxWeight f lam μ → 0 < lam → 0 < a →
  IsMaxWeight (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  edgeRootMultiplicity (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = edgeRootMultiplicity f lam μ a

def SwapCurveNeighborhood : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  HoldsForPositiveParameters (curveNeighborhood lam a) (· ⊆ Prod.swap ⁻¹' curveNeighborhood (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def CoordinateChangeTransport : Prop := ∀ (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), automorphismPointMap σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (automorphismPointMap σ z)) ∧ Function.Bijective (automorphismPointMap σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    automorphismPointMap σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (IsCompositeOrQuadraticNorm (σ f) → IsCompositeOrQuadraticNorm f) ∧ (HasQuadraticNormalForm (σ f) → HasQuadraticNormalForm f) ∧ (SectorExceptionalCase (σ f) (automorphismPointMap σ ⁻¹' S) → SectorExceptionalCase f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, automorphismPointMap σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    HasPowerSavingCount (σ f) S → HasPowerSavingCount f (automorphismPointMap σ '' S))

def SingleRootDichotomy : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ), IsMaxWeight f lam μ → 0 < lam → 0 < a → 1 ≤ edgeRootMultiplicity f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f) ∨ IsCompositeOrQuadraticNorm f ∨ (HasQuadraticNormalForm f ∧ edgeRootMultiplicity f lam μ a = 1)

def SingleRootAssembly : Prop := PowerSavingClosure → CoordinateChangeTransport → SwapPreservesSlice → SwapCurveNeighborhood → ExceptionalRootCases → SmallEdgeMultiplicityPowerSaving → TwoThirdsCasePowerSaving → OddMultiplicityLineCase →
  EvenCaseReduction → QuadraticIrrationalEvenCase → TrailingZeroQuadraticForm → SingleRootDichotomy

def ShearCentersRoot : Prop := ∀ (f : BinaryPolynomial2) (n : ℕ) (μ a s : ℚ), IsMaxWeight f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2,
  (∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ IsMaxWeight (σ f) n μ ∧
  (edgePolynomial (σ f) n μ).natTrailingDegree = edgeRootMultiplicity f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def UnitFractionMultBound : Prop := ∀ (f : BinaryPolynomial2) (q : ℕ) (μ : ℚ) (a : ℝ), IsMaxWeight f (1 / q) μ → 1 ≤ q → 0 < a →
  q * edgeRootMultiplicity f (1 / q) μ a ≤ (edgePolynomial f (1 / q) μ).natDegree

def SectorConclusion (f : BinaryPolynomial2) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), HoldsForPositiveParameters (powerSector lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ ContainsVerticalConeTails S) → HoldsForPositiveParameters (powerSector lam) (HasPowerSavingCount f) ∨ SectorExceptionalCase f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def IntegerSlopeReduction : Prop := ∀ (f : BinaryPolynomial2) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), IsMaxWeight f n μ → 1 ≤ n → HoldsForPositiveParameters (curveNeighborhood n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : BinaryPolynomial2, IsMaxWeight g n μ → (edgePolynomial g n μ).natTrailingDegree = edgeRootMultiplicity f n μ a → SectorConclusion g n) →
  HoldsForPositiveParameters (curveNeighborhood n a) (HasPowerSavingCount f) ∨ SectorExceptionalCase f S

def IntegerSlopeAssembly : Prop := PowerSavingClosure → CoordinateChangeTransport → ShearCentersRoot → IntegerSlopeReduction

def RootStripInduction : Prop := ∀ (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), IsMaxWeight f lam μ → 0 < lam → 0 < a →
  1 ≤ edgeRootMultiplicity f lam μ a → HoldsForPositiveParameters (curveNeighborhood lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : BinaryPolynomial2) (n : ℕ) (ν : ℚ), IsMaxWeight g n ν → 1 ≤ n → (edgePolynomial g n ν).natTrailingDegree = edgeRootMultiplicity f lam μ a →
    ((n : ℚ) = lam ∨ edgeRootMultiplicity f lam μ a < (edgePolynomial f lam μ).natDegree) → SectorConclusion g n) →
  HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f) ∨ SectorExceptionalCase f S

def RootStripAssembly : Prop := PowerSavingClosure → CoordinateChangeTransport → BoundedBelowEvenMultiplicity → SingleRootDichotomy → IntegerSlopeReduction → SwapPreservesSlice → SwapCurveNeighborhood → UnitFractionMultBound →
  RootStripInduction

def UniversalSectorConclusion : Prop := ∀ (f : BinaryPolynomial2) (lam : ℚ), f ≠ 0 → 0 < lam → SectorConclusion f lam

def AllSectorsAssembly : Prop := PowerSavingClosure → NewtonPolygonStep → MonomialDominancePowerSaving → QuadraticCaseTrichotomy → RootStripInduction → UniversalSectorConclusion

def Quantitative2 : Prop := ∀ f : BinaryPolynomial2, 3 ≤ f.totalDegree → HasPowerSavingCount f firstQuadrant ∨ SectorExceptionalCase f firstQuadrant

def PositiveQuadrantAssembly : Prop := PowerSavingClosure → OffRootDomination → MonomialDominancePowerSaving → CoordinateChangeTransport → RootStripInduction → UniversalSectorConclusion → Quantitative2

def WholePlaneDichotomy : Prop := ∀ f : BinaryPolynomial2, HasPowerSavingCount f Set.univ ∨ SectorExceptionalCase f Set.univ

def WholePlaneAssembly : Prop := PowerSavingClosure → CoordinateChangeTransport → QuadraticCaseTrichotomy → Quantitative2 → WholePlaneDichotomy

def RationalCurveParam : Prop := ∀ (G : BinaryPolynomial2) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def CurveHeightBound : Prop := ∀ f G : BinaryPolynomial2, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → budget z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def CurveValueSqrtCount : Prop := ∀ f H : BinaryPolynomial2, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def CurveCountAssembly : Prop := IntegralPointBoundOffPolynomialCurves → PolyDerivLowerCount → RationalCurveParam → CurveHeightBound → CurveValueSqrtCount

def LineFamilyNotInjective : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), HasLinearRayFamily f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def LineFamilyBoundedBelow : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), HasLinearRayFamily f S → BddBelow (Set.range (val f)) → IsCompositeOrQuadraticNorm f

def QuadraticFormNotInjective : Prop := ∀ f : BinaryPolynomial2, HasQuadraticNormalForm f → ¬ Function.Injective (val f)

def ExceptionalFormConsequences : Prop := CoordinateChangeTransport → LineFamilyNotInjective ∧ LineFamilyBoundedBelow ∧ QuadraticFormNotInjective

def IsInertEvenValuation {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def QuadraticNormCharacterExists : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → IsInertEvenValuation χ (x ^ 2 - Δ * y ^ 2).natAbs

def InertEvenHarmonicSum : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, IsInertEvenValuation χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def InertEvenCount : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, IsInertEvenValuation χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def HarmonicImpliesCount : Prop := InertEvenHarmonicSum → InertEvenCount

def DegenerateFormsSparse : Prop := ∀ f : BinaryPolynomial2, IsCompositeOrQuadraticNorm f → sourceLandauFew f

def DegenerateSparseAssembly : Prop := PolyDerivLowerCount → QuadraticNormCharacterExists → InertEvenCount → DegenerateFormsSparse

def SparseMissesNatural : Prop := ∀ f : BinaryPolynomial2, sourceLandauFew f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def BoundedBelowAssembly : Prop := LineFamilyBoundedBelow → WholePlaneDichotomy → CurveValueSqrtCount → DegenerateFormsSparse → sourceFewIfBelow

def NaturalRangeAssembly : Prop := sourceFewIfBelow → SparseMissesNatural → BinaryRangeNeNaturals

def PolynomialSectionCover : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), S = firstQuadrant ∨ S = Set.univ → HasPowerSavingCount f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def SqrtCountImpliesCover : Prop := CurveValueSqrtCount → PolynomialSectionCover

def FiniteCurvesMissPoint : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def IntegerBijectionAssembly : Prop := WholePlaneDichotomy → PolynomialSectionCover → FiniteCurvesMissPoint → LineFamilyNotInjective → QuadraticFormNotInjective → DegenerateFormsSparse → SparseMissesNatural →
  NoIntPairing2

def IsNatPairingPoly (f : BinaryPolynomial2) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def PairingDegreeAtMostTwo : Prop := ∀ f : BinaryPolynomial2, IsNatPairingPoly f → f.totalDegree ≤ 2

def PairingDegreeAssembly : Prop := Quantitative2 → PolynomialSectionCover → FiniteCurvesMissPoint → LineFamilyNotInjective → DegenerateFormsSparse → SparseMissesNatural → PairingDegreeAtMostTwo

def PairingQuadraticShape : Prop := ∀ f : BinaryPolynomial2, IsNatPairingPoly f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def QuadraticShapeAssembly : Prop := LineFamilyNotInjective → DegenerateFormsSparse → SparseMissesNatural → PairingQuadraticShape

def PairingCoefficientValues : Prop := ∀ (f : BinaryPolynomial2) (d e g : ℚ), IsNatPairingPoly f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def CantorPairingAssembly : Prop := PairingDegreeAtMostTwo → PairingQuadraticShape → PairingCoefficientValues → PairingUnique2

structure PackingReductionLemmas : Prop where
  jacobian_implies_deriv_bounds : JacobianImpliesDerivBounds
  powerSaving_closure : PowerSavingClosure
  power_saving_of_dyadic_bounds : DyadicPowerSavingCriterion
  poly_deriv_lower_count : PolyDerivLowerCount
  uniform_weighted_edge_approx : WeightedLeadingApprox
  root_deriv_lower_bound : ApproxImpliesDerivBound
  away_root_bound_of_edge_approx : ApproxImpliesOffRoot
  domination_of_away_root_bound : OffRootImpliesNewtonStep
  weighted_lattice_count : MonomialDominancePowerSaving
  quadratic_case_trichotomy : QuadraticCaseTrichotomy
  even_edge_mult_of_edge_approx : ApproxImpliesEvenMult
  algebraic_slope_strip_count : IrrationalLineCount
  assemble_power_region_count : GenericRootAssembly
  weighted_root_multiplicity_cases : ExceptionalRootCases
  second_partial_of_two_thirds_double_root : TwoThirdsDerivForm
  three_point_cusp_value_bound : TwoThirdsTripleSpread
  edge_count_of_three_point_exclusion : TwoThirdsAssembly
  assemble_irrational_line_count : OddCaseAssembly
  quadratic_edge_root_dichotomy : EvenCaseReduction
  derive_affine_offset_estimates : DerivBoundsImplyHeight
  horizontal_gap_of_partial_bounds : EvenCaseSpacingBound
  assemble_scaled_affine_line_estimate : EvenCaseAssembly
  trailing_zero_quadratic_form : TrailingZeroQuadraticForm
  swap_preserves_edge_multiplicity : SwapPreservesSlice
  swap_power_region_containment : SwapCurveNeighborhood
  transport : CoordinateChangeTransport
  assemble_edge_root_alternatives : SingleRootAssembly
  exists_shear_with_trailing_degree : ShearCentersRoot
  reciprocal_edge_multiplicity_bound : UnitFractionMultBound
  power_region_reduction : IntegerSlopeAssembly
  assemble_edge_root_induction : RootStripAssembly
  all_sectors_conclusion : AllSectorsAssembly
  assemble_first_quadrant_alternative : PositiveQuadrantAssembly
  assemble_four_quadrants : WholePlaneAssembly
  parameter : RationalCurveParam
  curve_height_bound : CurveHeightBound
  curve_value_sqrt_count : CurveCountAssembly
  assemble_lattice_obstructions : ExceptionalFormConsequences
  quadratic_norm_character_exists : QuadraticNormCharacterExists
  admissible_reciprocal_sum_bound : InertEvenHarmonicSum
  count_bound_from_prime_power_sieve : HarmonicImpliesCount
  few_values_of_special_form : DegenerateSparseAssembly
  exists_missing_nat_of_landau_bound : SparseMissesNatural
  assemble_bounded_below_value_cases : BoundedBelowAssembly
  natural_range_obstruction : NaturalRangeAssembly
  section_coverage_of_sparse_count : SqrtCountImpliesCover
  exists_nat_pair_avoiding_curves : FiniteCurvesMissPoint
  assemble_bijection_obstructions : IntegerBijectionAssembly
  total_degree_le_two_of_bijection : PairingDegreeAssembly
  quadratic_case_reduction : QuadraticShapeAssembly
  quadratic_bijection_coefficients : PairingCoefficientValues
  real_case_of_rational_case : CantorPairingAssembly

theorem PackingReductionLemmas.binary_values_and_pairings_from_estimates (h : PackingReductionLemmas) (J : BinaryJacobianDeterminantBound) (K : IntegralPointBoundOffPolynomialCurves) :
    BinaryRangeNeNaturals ∧ sourceFewIfBelow ∧ PairingUnique2 ∧ NoIntPairing2 := by
  have c := h.jacobian_implies_deriv_bounds J
  have d := h.root_deriv_lower_bound h.uniform_weighted_edge_approx
  have a := h.away_root_bound_of_edge_approx h.uniform_weighted_edge_approx
  have t := h.assemble_edge_root_alternatives h.powerSaving_closure h.transport h.swap_preserves_edge_multiplicity h.swap_power_region_containment h.weighted_root_multiplicity_cases
    (h.assemble_power_region_count c h.power_saving_of_dyadic_bounds h.poly_deriv_lower_count d) (h.edge_count_of_three_point_exclusion c h.power_saving_of_dyadic_bounds h.poly_deriv_lower_count d h.second_partial_of_two_thirds_double_root h.three_point_cusp_value_bound)
    (h.assemble_irrational_line_count c h.power_saving_of_dyadic_bounds d h.algebraic_slope_strip_count) h.quadratic_edge_root_dichotomy
    (h.assemble_scaled_affine_line_estimate c h.power_saving_of_dyadic_bounds h.algebraic_slope_strip_count (h.derive_affine_offset_estimates c) h.horizontal_gap_of_partial_bounds) h.trailing_zero_quadratic_form
  have s := h.assemble_edge_root_induction h.powerSaving_closure h.transport (h.even_edge_mult_of_edge_approx h.uniform_weighted_edge_approx) t
    (h.power_region_reduction h.powerSaving_closure h.transport h.exists_shear_with_trailing_degree) h.swap_preserves_edge_multiplicity h.swap_power_region_containment h.reciprocal_edge_multiplicity_bound
  have m := h.assemble_first_quadrant_alternative h.powerSaving_closure a h.weighted_lattice_count h.transport s
    (h.all_sectors_conclusion h.powerSaving_closure (h.domination_of_away_root_bound a) h.weighted_lattice_count h.quadratic_case_trichotomy s)
  have w := h.assemble_four_quadrants h.powerSaving_closure h.transport h.quadratic_case_trichotomy m
  have v := h.curve_value_sqrt_count K h.poly_deriv_lower_count h.parameter h.curve_height_bound
  obtain ⟨o₁, o₂, hThirdOpposite⟩ := h.assemble_lattice_obstructions h.transport
  have l := h.few_values_of_special_form h.poly_deriv_lower_count h.quadratic_norm_character_exists (h.count_bound_from_prime_power_sieve h.admissible_reciprocal_sum_bound)
  have b := h.assemble_bounded_below_value_cases o₂ w v l
  exact ⟨h.natural_range_obstruction b h.exists_missing_nat_of_landau_bound, b,
    h.real_case_of_rational_case (h.total_degree_le_two_of_bijection m (h.section_coverage_of_sparse_count v) h.exists_nat_pair_avoiding_curves o₁ l h.exists_missing_nat_of_landau_bound)
      (h.quadratic_case_reduction o₁ l h.exists_missing_nat_of_landau_bound) h.quadratic_bijection_coefficients,
    h.assemble_bijection_obstructions w (h.section_coverage_of_sparse_count v) h.exists_nat_pair_avoiding_curves o₁ hThirdOpposite l h.exists_missing_nat_of_landau_bound⟩

end ArithmeticCore.Deduction2.BinaryValues2
