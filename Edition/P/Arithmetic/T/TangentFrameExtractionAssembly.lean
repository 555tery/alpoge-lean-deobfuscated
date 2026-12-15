/- Reading edition
Combines sequence choice, minimal vector bounds, pigeonhole rank arguments, p-adic
integrality and cluster independence reductions to show large point sets admit a point
with many independent small tangent vectors.
-/

module
public import P.Vojta.M.MinimalConjugateGeneratorCounting
public import P.Vojta.P.PrimeSelectionArithmeticFoundations
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.TangentFrames
open Filter MvPolynomial ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Compatibility

variable {n R : ℕ}

def IsTangentVector2 (F : Fin R → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (V : Fin n → ℚ) : Prop :=
  ∀ k, ∑ j, (eval x (pderiv j (F k)) : ℚ) * V j = 0

structure TangentWitness (F : Fin R → MvPolynomial (Fin n) ℤ) (par : Finset (Fin n)) (c : ℤ) (x V : Fin n → ℤ) :
    Prop where
  param : ∀ j ∈ par, V j = 0
  zero : ∀ j, x j = 0 → V j = 0
  tangent : IsTangentVector2 F x fun j => (V j : ℚ)
  divides : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → ∀ j, V j = 0 ∨ padicValInt q (x j) ≤ padicValInt q (V j)

structure HasBoundedFibers (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n) (C J : ℝ)
    (r : Fin n → ℝ) (T : Set (Fin n → ℤ)) : Prop where
  zeros : ∀ x ∈ T, ∀ k, eval x (F k) = 0
  size : ∀ x ∈ T, ∀ j, |(x j : ℝ)| ≤ Real.exp (C * J)
  param : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ par, x j = y j
  close : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ zc, |((x j - y j : ℤ) : ℝ)| ≤ r j
  modulus : ∀ x ∈ T, x i₀ ≠ 0

def hasIndependentTangents (d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (b : Fin n → ℝ) (x : Fin n → ℤ) : Prop :=
  ∃ V : Fin d → Fin n → ℤ, (∀ a, TangentWitness F par (x i₀) x (V a)) ∧ (∀ a, ∀ j ∈ zc, |(V a j : ℝ)| ≤ b j) ∧
    LinearIndependent ℚ fun a (j : zc) => (V a j : ℚ)

def avoidsLowDegreeCurves {d : ℕ} (map_log_jacobian_det : Fin d → Fin n) (D : ℕ) (δ J : ℝ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∀ G : MvPolynomial (Fin d) ℚ, G ≠ 0 → G.totalDegree ≤ D →
    ((T.filter fun x => eval (fun a => (x (map_log_jacobian_det a) : ℚ)) G = 0).card : ℝ) ≤ Real.exp (δ * J / 3)

def frameExtractionStatement : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (map_log_jacobian_det : Fin d → Fin n) (C δ γ : ℝ), 0 < δ → 0 < γ → i₀ ∈ par → (∀ a, map_log_jacobian_det a ∈ zc) →
    ∃ D : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (T : Finset (Fin n → ℤ)), HasBoundedFibers F par zc i₀ C J r T →
      Real.exp (δ * J) ≤ T.card → avoidsLowDegreeCurves map_log_jacobian_det D δ J T →
        ∃ x ∈ T, hasIndependentTangents d F par zc i₀ (fun j => Real.exp (γ * J) * r j) x

def avoidsBoundedRelations {σ : Type} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : σ → ℚ) : Prop := ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e →
  (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → aeval t P = 0 → P = 0

def Choice : Prop := ∀ (n d k : ℕ) (map_log_jacobian_det : Fin d → Fin n), ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ e, 0 < ρ e) ∧ ∀ e : ℕ,
  ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ T : Finset (Fin n → ℤ), Real.exp (δ * J) ≤ T.card → avoidsLowDegreeCurves map_log_jacobian_det e δ J T →
    ∃ x : Fin k → Fin n → ℤ, (∀ l, x l ∈ T) ∧ avoidsBoundedRelations ρ e J fun p : Fin k × Fin d => (x p.1 (map_log_jacobian_det p.2) : ℚ)

def isBadSequence {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (map_log_jacobian_det : Fin d → Fin n) (C γ : ℝ) (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (r : Fin n → ℝ) {k : ℕ}
    (y : Fin (k + 1) → Fin n → ℤ) : Prop :=
  HasBoundedFibers F par zc i₀ C J r (Set.range y) ∧
    (∀ l : Fin k, ¬ hasIndependentTangents d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)) ∧
    avoidsBoundedRelations ρ e J fun p : Fin k × Fin d => (y p.1.succ (map_log_jacobian_det p.2) : ℚ)

def EventualBadSequenceExclusion : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (map_log_jacobian_det : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, map_log_jacobian_det a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (r : Fin n → ℝ) (y : Fin (k + 1) → Fin n → ℤ),
      ¬ isBadSequence F par zc i₀ map_log_jacobian_det C γ ρ e J r y

structure BadSequenceLimit {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (map_log_jacobian_det : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : ProductCompatibility
  x : Fin (k + 1) → Fin n → 𝒮.𝔸.L
  y : ℕ → Fin (k + 1) → Fin n → ℤ
  r : ℕ → Fin n → ℝ
  val : ∀ l j, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (x l j) = y i l j
  badLocus : ∀ e : ℕ, ∀ᶠ i in 𝒮.U, isBadSequence F par zc i₀ map_log_jacobian_det C γ ρ e (𝒮.J i) (r i) (y i)

def noIndependentClusterSequence : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (map_log_jacobian_det : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, map_log_jacobian_det a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → IsEmpty (BadSequenceLimit F par zc i₀ map_log_jacobian_det C γ k ρ)

def clusterSequenceIndependence : Prop := ∀ {n R d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n))
  (i₀ : Fin n) (map_log_jacobian_det : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (Z : BadSequenceLimit F par zc i₀ map_log_jacobian_det C γ k ρ),
    (∀ e, 0 < ρ e) → ∀ P : MvPolynomial (Fin k × Fin d) Z.𝒮.𝔸.L, (∀ a, Z.𝒮.𝔸.SmallHeight (P.coeff a)) →
      eval (fun p => Z.x p.1.succ (map_log_jacobian_det p.2)) P = 0 → P = 0

def TangentFrameLocalBounds {k s : ℕ} (Λ : ℝ) (y : Fin (k + 1) → Fin n → ℤ) (D : Fin s → Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ a l j, |(D a l j : ℝ)| ≤ Real.exp Λ * |(y l j : ℝ)| ∧
    |((D a l j - D a 0 j : ℚ) : ℝ)| ≤ Real.exp Λ * |((y l j - y 0 j : ℤ) : ℝ)|) ∧
  ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ a l j,
    (y l j ≠ 0 → padicNorm q (D a l j / y l j - padicValRat q (y l j) * ρ a) ≤ 1) ∧
    (y l j ≠ y 0 j → padicNorm q ((D a l j - D a 0 j) / (y l j - y 0 j : ℤ) -
      padicValRat q ((y l j - y 0 j : ℤ) : ℚ) * ρ a) ≤ 1)

def AsymptoticDeterminantVanishing : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (map_log_jacobian_det : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, map_log_jacobian_det a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η > (0 : ℝ),
    ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (s : ℕ) (y : Fin (k + 1) → Fin n → ℤ)
      (D : Fin s → Fin (k + 1) → Fin n → ℚ), HasBoundedFibers F par zc i₀ C J r (Set.range y) → TangentFrameLocalBounds (η * J) y D →
      (∀ a l, IsTangentVector2 F (y l) (D a l)) →
      LinearIndependent ℚ (fun (p : Fin k × Fin d) (a : Fin s) => D a p.1.succ (map_log_jacobian_det p.2)) →
        ∃ l : Fin k, hasIndependentTangents d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)

def pigeonholeBoxRank : Prop := ∀ (N H M : ℕ) (cl : (Fin N → Fin (H + 1)) → Fin M), 0 < M →
  ∃ c : Fin M, (H + 1) ^ N ≤ M * (H + 1) ^ Module.finrank ℚ (Submodule.span ℚ
    {v : Fin N → ℚ | ∃ x y, cl x = c ∧ cl y = c ∧ v = fun b => ((x b : ℕ) : ℚ) - ((y b : ℕ) : ℚ)})

def rankForcesSurjectiveProjection : Prop := ∀ (k d : ℕ) (W : Submodule ℚ (Fin k → Fin d → ℚ)), (d - 1) * k < Module.finrank ℚ W →
  ∃ l : Fin k, W.map (LinearMap.proj l) = ⊤

def padicApproxIntegrality : Prop := ∀ (f : ℤ) (v : ℚ), f ≠ 0 → (∀ q : Nat.Primes, ∃ ρ : ℚ, padicNorm q ρ ≤ (q : ℕ) ∧
  padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1) → v.den = 1 ∧ ∀ q : Nat.Primes, ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
    padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1 → v = 0 ∨ padicValInt q f ≤ padicValInt q v.num

def determinantVanishingReduction : Prop := pigeonholeBoxRank → rankForcesSurjectiveProjection → padicApproxIntegrality → AsymptoticDeterminantVanishing
def clusterIndependenceReduction : Prop := Assumptions2.PlaceResidueProperties → clusterSequenceIndependence
def clusterSequenceExclusionReduction : Prop := Assumptions2.PlaceResidueProperties → ScaledEmbeddingsExist → RationalRowTransformBound → V.Torsion2.independentDerivationRows → clusterSequenceIndependence →
  AsymptoticDeterminantVanishing → noIndependentClusterSequence
def BadSequenceExclusionReduction : Prop := BoundedUltraproductExists → noIndependentClusterSequence → EventualBadSequenceExclusion
def framesFromChoiceAndMinimal : Prop := Choice → EventualBadSequenceExclusion → frameExtractionStatement

theorem frame_extraction_holds (values : Assumptions2.PlaceResidueProperties) (hInput42 : BoundedUltraproductExists) (reduction9 : ScaledEmbeddingsExist)
    (pole : RationalRowTransformBound) (rank : V.Torsion2.independentDerivationRows) (choice : Choice) (box : pigeonholeBoxRank)
    (component : rankForcesSurjectiveProjection) (integral : padicApproxIntegrality) (hComponentAux5 : determinantVanishingReduction) (hFormula9 : clusterIndependenceReduction)
    (sequence : clusterSequenceExclusionReduction) (relation : BadSequenceExclusionReduction) (frames : framesFromChoiceAndMinimal) : frameExtractionStatement :=
  frames choice (relation hInput42 (sequence values reduction9 pole rank (hFormula9 values) (hComponentAux5 box component integral)))

end ArithmeticCore.IntegralPointCounting2.TangentFrames
