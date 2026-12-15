/- Reading edition
Defines Witt-vector matrix actions, monomial twists and vanishing-order submodules, then
states auxiliary polynomial existence and how derivatives lower vanishing order or lower
weight under these actions.
-/

module
public import P.Arithmetic.E.ExposureRuleSystemsAndValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def matrixWittFamily (m N : ℕ) (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) :
    CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* CoordPolynomial K fun _ : Fin N => m + 1) (squareSite i j) *
      wittVariables p (fun _ : Fin N => m + 1) K j

def weightedHomogenizedWittFamily (m N : ℕ) (e : Fin N → ℕ) : CoordinateFamily p (Fin N) (CoordPolynomial K fun _ :
    Fin (N + 1) => m + 1) :=
  fun i => wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ

def firstCoordinateWeightAtLeast (m N : ℕ) (s : ℝ) : Submodule K (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def AuxiliaryPolynomialExistence3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (squareSite : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) * N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N (squareSite f)) P₀ ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) (ev K (fun _ : Fin N =>
            m + 1) (matrixWittFamily p K m N (squareSite f)) P₀) ∈
          firstCoordinateWeightAtLeast p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def DerivativeVanishingOrderLoss : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (squareSite : Matrix (Fin N) (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : CoordPolynomial K fun _ : Fin N => m + 1) (σ : ℝ), squareSite.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) (ev K (fun _ : Fin N =>
        m + 1) (matrixWittFamily p K m N squareSite) P) ∈
      firstCoordinateWeightAtLeast p K m N σ →
    ∀ I : WittMultiIndex fun _ : Fin N => m + 1, indexWeight p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e)
          (ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N squareSite) (D p K I P)) ∈
        firstCoordinateWeightAtLeast p K m N (σ - (m + 1) * (r₁ + 1) * c)

def MatrixDerivativeWeightLoss : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (squareSite : Matrix (Fin N) (Fin N) (WittVector p K))
    (P : CoordPolynomial K fun _ : Fin N => m + 1) (δ c : ℝ), squareSite.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N squareSite) P ∈ weightAtLeast p (fun _ : Fin N =>
        m + 1) K (indicatorWeight2 {j}) δ) →
    ∀ I : WittMultiIndex fun _ : Fin N => m + 1, indexWeight p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N squareSite) (D p K I P) ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {j}) (δ - c)

end ArithmeticCore.Roth2.Subspace2
