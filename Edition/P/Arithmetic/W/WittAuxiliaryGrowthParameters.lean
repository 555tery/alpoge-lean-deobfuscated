/- Reading edition
Defines the parameter matrix, auxiliary polynomial existence conditions, bounded
derivative ideal certificates, and explicit functions controlling certificate depth and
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

def BoundedDerivativeIdealCertificate (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : CoordPolynomial K (constantDepth 2 (m + 1))) (γ : ℝ),
    Q ≠ 0 → Q ∈ exactWeight p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ K h ∈ derivativeIdeal p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q

def firstPowerExponent (q : ℕ) : ℕ := q + 4

def secondPowerExponent (q : ℕ) : ℕ := 3 * q + 16

def matrixAuxiliaryOffset (q : ℕ) : ℕ := firstPowerExponent q + 1 + 2 * secondPowerExponent q

def rootAuxiliaryOffset (q : ℕ) : ℕ := matrixAuxiliaryOffset q + 3

def certificateDepth (q l : ℕ) : ℕ := 4 ^ ((l + firstPowerExponent q + 1) / 2) - 1

def certificateSizeBound (q l : ℕ) : ℕ :=
  (2 * (8 * (certificateDepth q l + 1) ^ 2 * (l + (matrixAuxiliaryOffset q + 2))) + 1) ^ (4 * certificateDepth q l + 2)

end ArithmeticCore.Gadget.LocalCertificateExistence
