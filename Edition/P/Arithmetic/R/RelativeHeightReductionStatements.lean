/- Reading edition
States lifting, bounded relation, and relative growth conditions for regular systems and
formulates a reduction using bounded inverses at algebraic roots.
-/

module
public import P.Vojta.Q.QuantitativeEliminationInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.WittConstruction ArithmeticCore.V.Derivations2
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open ArithmeticCore.V.Main7 (InvMemOfValNeZero)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

def relationLiftStatement : Prop := RegularSystemExtension → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  IsRegularSystemAt (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : RationalPoint2 K F), InvMemOfValNeZero z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      IsRegularSystemAt (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def RelationStatement : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    HasBoundedRelation g ((g + 1) * (1 + ∑ k, ht (c k))) t

def relativeGrowthStatement (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ → UnivariateCoefficientBound g W →
  UnivariateCoefficientBound g B → (∀ l, UnivariateCoefficientBound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ evaluationHom2 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    evaluationHom2 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evaluationHom2 (algebraMap F K ∘ c) x θ) W = 0 →
  IsMinimalForEvaluation (algebraMap F K ∘ c) (x ∘ e) (evaluationHom2 (algebraMap F K ∘ c) x θ) W →
  evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evaluationHom2 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evaluationHom2 (algebraMap F K ∘ c) x θ) B * x l =
    evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evaluationHom2 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ImportedModel γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      IsStandard (G^[4] g) 𝓜 (differenceChartEquations c) ∧ 𝓜.W = W ∧
      IsPoint2 𝓜 (algebraMap F K ∘ c) (x ∘ e) (evaluationHom2 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), VanishesOnIdeal (differenceChartEquations c) c'' →
        IsPoint2 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evaluationHom2 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * evaluationHom2 c'' (v' ∘ co) (den f) = evaluationHom2 c'' (v' ∘ co) (num f)) ∧
          ∀ h, evaluationHom2 (algebraMap F K ∘ c) x h = 0 → evaluationHom2 c'' (v' ∘ co) h = 0

def relativeHeightModel : Prop := IndependentRelationsSpecialize → FrameRelationsSpecialize → ∀ a G, IsGrowthFunction a G → BoundedInverseAtRoot G → relativeGrowthStatement G

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
