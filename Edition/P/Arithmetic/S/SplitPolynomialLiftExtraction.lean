/- Reading edition
Defines a polynomial splitting and restricted Jacobian, then formulates sufficient
derivative and minimal coefficient conditions for extracting a bounded homogeneous lift.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

variable {ι : Type} [DecidableEq ι]

def splitOptionIndex (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def splitOptionPolynomial (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (splitOptionIndex T) W)

def restrictedJacobian2 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

def RegularJacobianNonvanishing2 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), IsRegularSystemAt T ρ x → aeval x (restrictedJacobian2 T ρ).det ≠ 0

def JacobianDualDerivationsExist : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (restrictedJacobian2 T ρ).det else 0

def DerivativeVanishing : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def BoundedMinimalSplitCoefficient : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → Bounded2 g W → ∃ β : {i // i ∉ T} →₀ ℕ, (splitOptionPolynomial T W).coeff β ≠ 0 ∧
      Bounded2 g ((splitOptionPolynomial T W).coeff β) ∧
    ∀ β' ∈ (splitOptionPolynomial T W).support, β.degree ≤ β'.degree

def SplitEvaluationAgreement : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (splitOptionPolynomial T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def LiftExtractionOfSplitDerivatives : Prop := RegularJacobianNonvanishing2 → JacobianDualDerivationsExist →
    DerivativeVanishing → BoundedMinimalSplitCoefficient →
  SplitEvaluationAgreement → AlgebraicSizeOfRegularRelation

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
