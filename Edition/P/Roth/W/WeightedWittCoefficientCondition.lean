/- Reading edition
Formulates the exact weight condition for the jth Witt coefficient obtained by evaluating
a weighted homogeneous integer polynomial in Witt variables.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def WittAevalCoeffExactWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ) (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) G).coeff j ∈
      exactWeight p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (w l : ℝ)) ((d : ℝ) * (p :
          ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ArithmeticCore.Roth2
