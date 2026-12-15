/- Reading edition
Defines generic and specialized linear forms and states bounded relation, derivative
recovery, and minimal factor conditions for regular polynomial systems.
-/

module
public import P.Vojta.Q.QuantitativeEliminationInterfaces
public import P.Vojta.A.AdmissibleGrowthAndForwardSteps

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

def linearFormSubstitution2 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def linearFormSpecialization {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def BoundedLinearFormRelation : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded2 g (ρ i)) → IsRegularSystemAt (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded2 (G g) P ∧ subst c P ≠ 0 ∧
      aeval (linearFormSubstitution2 x (x ∘ e)) (subst c P) = 0

def LinearFormDerivativeRecovery : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (linearFormSubstitution2 x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (linearFormSpecialization μ x t) V = 0 ∧
    aeval (linearFormSpecialization μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (linearFormSpecialization μ x t) (pderiv (.inr none) V) = -aeval (linearFormSpecialization μ x t) (pderiv (.inl l) V)

def ExistsMinimalRelationDivisor : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V : MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def LinearFormRelationFromSystemElimination : Prop := ∀ a G, IsGrowthFunction a G → boundedAlgebraicRelation a G → BoundedLinearFormRelation a G^[2]

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
