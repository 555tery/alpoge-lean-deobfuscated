/- Reading edition
Defines matrix and root auxiliary polynomial existence conditions, a derivative ideal
elimination condition, and explicit functions controlling certificate depth and
elimination degree.
-/

module
public import P.Arithmetic.S.SquarefreeFormWittConstraints
public import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def parameterMatrix {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def MatrixAuxiliaryExistence (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WittAuxiliary.AuxVar B' m (l * T) ((l + c) * T) T P

def NonzeroRootConstraintExists (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ rootConstraintSpace p K m θ r l T s

def BoundedHomogeneousElimination (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q

def firstPowerExponent (q : ℕ) : ℕ := q + 4

def secondPowerExponent (q : ℕ) : ℕ := 3 * q + 16

def matrixAuxiliaryOffset (q : ℕ) : ℕ := firstPowerExponent q + 1 + 2 * secondPowerExponent q

def rootAuxiliaryOffset (q : ℕ) : ℕ := matrixAuxiliaryOffset q + 3

def certificateDepth (q l : ℕ) : ℕ := 4 ^ ((l + firstPowerExponent q + 1) / 2) - 1

def certificateSizeBound (q l : ℕ) : ℕ :=
  (fun N : ℕ => (N + 1) * N)^[2 * certificateDepth q l] (2 * (8 * (certificateDepth q l + 1) ^ 2 * (l + (matrixAuxiliaryOffset q + 2))))

end ArithmeticCore.Gadget.LocalCertificateExistence
