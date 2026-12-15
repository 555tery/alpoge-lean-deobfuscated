/- Reading edition
States as propositions that finitely generated subalgebras lie in principal opens,
principal opens grow under multiplication, homomorphisms are determined by coordinates,
specialization bounds are monotone, and algebraic dependence relations exist over
principal opens.
-/

module
public import P.AdditionalResults.P.PrincipalOpenSpecializationModels

@[expose] public section

namespace ArithmeticCore.V.Bounded2

open StatementData MvPolynomial

def FgSubalgebraInPrincipalOpen : Prop :=
  ∀ (P : Pair) (A : Subalgebra ℚ P.K), A.FG →
    ∃ g : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x g ≠ 0 ∧ A ≤ P.adjoinCoordinatesAndInv g

def PrincipalOpenMonotone : Prop :=
  ∀ (P : Pair) (g h : MvPolynomial (Fin (P.M + 1)) ℚ), aeval P.x (g * h) ≠ 0 → P.adjoinCoordinatesAndInv g ≤
      P.adjoinCoordinatesAndInv (g * h)

def AlgHomExtOnCoords : Prop :=
  ∀ (P : Pair) (g : MvPolynomial (Fin (P.M + 1)) ℚ) (F : Type) [Field F] [CharZero F] (φ ψ : P.adjoinCoordinatesAndInv g →ₐ[ℚ] F),
    (∀ i, φ ⟨P.x i, P.coordinate_mem_space g i⟩ = ψ ⟨P.x i, P.coordinate_mem_space g i⟩) → φ = ψ

def SpecializationBoundMonotone : Prop :=
  ∀ (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) (U V : P.SpecializationModel f), U.A ≤ V.A →
    ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.SpecializationHeightBound m k U d ε err → P.SpecializationHeightBound m k V d ε err

def TranscendenceBasisAlgebraic : Prop :=
  ∀ (P : Pair) (r : Fin P.n → P.K), AlgebraicIndependent ℚ r →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range r)) P.K

def IntegralDependenceOnOpen : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (D : ℕ) (a : Fin (P.M + 1) → Fin (D + 1) → MvPolynomial (Fin N) ℚ),
      aeval P.x g ≠ 0 ∧ (∀ i, f i ∈ P.adjoinCoordinatesAndInv g) ∧ (f 0)⁻¹ ∈ P.adjoinCoordinatesAndInv g ∧
      (∀ i e, (a i e).totalDegree ≤ D) ∧
      (∀ i, (aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)))⁻¹ ∈ P.adjoinCoordinatesAndInv g) ∧
      (∀ i, aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)) ≠ 0) ∧
      ∀ i, ∑ e : Fin (D + 1), aeval (fun j : Fin N => f j.succ / f 0) (a i e) * P.x i ^ (e : ℕ) = 0

end ArithmeticCore.V.Bounded2
