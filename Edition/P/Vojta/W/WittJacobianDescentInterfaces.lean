/- Reading edition
Defines Witt component polynomials, partial evaluations freezing selected coordinates, and
propositional interfaces for a derivative formula and ideal membership descent, which
together imply generic lifting from regular lifting.
-/

module
public import P.Vojta.W.WeightedWittPerturbationHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def coordPoly (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : JetCoeffIndex K (m + 1) ι :=
  (evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def wittCoord (x : CoordinateFamily p ι Ω) (v : CoordIndex fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def partialSpecialization (T : Finset ι) (x : CoordinateFamily p ι Ω) :
    JetCoeffIndex K (m + 1) ι →ₐ[K] MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (wittCoord (m := m) x v) else X v
end Defs

def wittFamilyCoordinateStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : CoordinateFamily p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (coordPoly (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def WittLiftStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : CoordinateFamily p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (JetCoeffIndex K (m + 1) ι)) (f : JetCoeffIndex K (m + 1) ι) (s : MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω),
    eval (wittCoord x) s ≠ 0 →
    s * partialSpecialization T x f ∈ Ideal.span (partialSpecialization T x '' G) →
    ∃ s' : JetCoeffIndex K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def GenericLiftingReduction : Prop := wittFamilyCoordinateStatement → WittLiftStatement → GenericApproximationFromWittApproximation

end ArithmeticCore.V.FourPointHypotheses
