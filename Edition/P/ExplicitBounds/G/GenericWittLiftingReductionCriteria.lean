/- Reading edition
Defines Witt coordinate polynomials and partial specialization, then formulates a
reduction of generic lifting to a derivative identity and descent of ideal membership.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def wittComponentPolynomial (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    Construction6.TruncWittPoly K (m + 1) ι :=
  (Construction6.wittEval p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def wittCoordValue (x : CoordinateFamily p ι Ω) (v : CoordIndex fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def specializeWittCoords (T : Finset ι) (x : CoordinateFamily p ι Ω) :
    Construction6.TruncWittPoly K (m + 1) ι →ₐ[K] MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (wittCoordValue (m := m) x v) else X v
end Defs

def WittComponentDiagonalDerivative : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : CoordinateFamily p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (wittComponentPolynomial (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def IdealMembershipDescentOfInjectiveEval : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : CoordinateFamily p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (Construction6.TruncWittPoly K (m + 1) ι)) (f : Construction6.TruncWittPoly K (m + 1) ι) (s :
      MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω),
    eval (wittCoordValue x) s ≠ 0 →
    s * specializeWittCoords T x f ∈ Ideal.span (specializeWittCoords T x '' G) →
    ∃ s' : Construction6.TruncWittPoly K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def ReductionToDerivativeAndIdealDescent : Prop := WittComponentDiagonalDerivative →
    IdealMembershipDescentOfInjectiveEval → genericLiftingFromRegularLifting

end ArithBounds.ProjectiveEstimates.OrderedLevels
