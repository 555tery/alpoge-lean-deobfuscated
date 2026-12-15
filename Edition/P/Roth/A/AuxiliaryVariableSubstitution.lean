/- Reading edition
Defines an extra-variable substitution homomorphism with weight functions and statements
asserting lifts exist, substituted polynomials lie in relation submodules, and satisfy
explicit weighted degree bounds.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def baseCoordIndex (R : ℕ) (i : Fin 3) : FactorSystemVar R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def substitutionHom (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) =>
        n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : FactorSystemVar R => n) :=
  aeval fun v => Option.elim v.1.1 ((wittFactorRelations p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(baseCoordIndex R i, v.1.2), v.2⟩ : CoordIndex (fun _ : FactorSystemVar R => n))

def degreeWeights (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def auxOnlyWeight : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def fiberWeights : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def LiftExistsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    A ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (binaryFormWittEval p n F) t →
    ∃ Q ∈ exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E ⊓
        weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights t,
      substitutionHom p n R F Q = renameBinaryToFactorSystem p n R A

def SubstitutionMemRelation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E ⊓
        weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) auxOnlyWeight 1 →
    substitutionHom p n R F Q ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) *
        weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k

def SubstitutionWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : FactorSystemVar R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E ⊓
        weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights t ⊓
        weightBelow p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) auxOnlyWeight 1 →
    substitutionHom p n R F Q ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 E ⊓
        weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) τ (lam * ((1 +
            s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        weightAtLeast p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (valueSlotWeight R) ((t : ℝ) - 1)

end ArithmeticCore.Roth2
