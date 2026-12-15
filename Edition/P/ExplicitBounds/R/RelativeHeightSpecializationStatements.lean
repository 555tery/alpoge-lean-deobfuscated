/- Reading edition
Formulates lifting regular systems to algebraically independent coordinates, obtaining
small height relations and constructing bounded specializations that preserve polynomial
relations.
-/

import P.ExplicitBounds.E.EffectivePointModelRequirements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds
open ArithmeticCore MvPolynomial NumberField _root_.StatementData ArithmeticCore.V ArithmeticCore.V.Vojta
    ProjectiveEstimates.OrderedLevels
  ArithBounds.FrameSpecialization
open Fintype (card)

def RegularSystemIndependentLift : Prop := DifferentialSpecialization.RationalExtensions.RegularSystemLift →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  IsRegularSystemAt (Finset.univ.map e) (fun i => DifferentialSpecialization.RationalExtensions.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : ArithmeticCore.V.RationalPoint2 K F),
        DifferentialSpecialization.IsLocalPoint z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      IsRegularSystemAt (Finset.univ.map e)
          (fun i => DifferentialSpecialization.RationalExtensions.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def BoundedRelationOfPolynomialRoot : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → DifferentialSpecialization.RationalExtensions.subst c q ≠
      0 →
    aeval t (DifferentialSpecialization.RationalExtensions.subst c q) = 0 → hasSmallHeightRelation g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def BoundedRelationPreservingSpecialization (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ →
      UnivariateCoefficientBound g W →
  UnivariateCoefficientBound g B → (∀ l, UnivariateCoefficientBound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ evalParamsAndVars (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    evalParamsAndVars (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalAtRoot (algebraMap F K ∘ c) (x ∘ e) (evalParamsAndVars (algebraMap F K ∘ c) x θ) W = 0 →
  ArithBounds.FrameSpecialization.IsMinimalAtRoot (algebraMap F K ∘ c) (x ∘ e) (evalParamsAndVars (algebraMap F K ∘ c) x θ) W
      →
  evalAtRoot (algebraMap F K ∘ c) (x ∘ e) (evalParamsAndVars (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalAtRoot (algebraMap F K ∘ c) (x ∘ e) (evalParamsAndVars (algebraMap F K ∘ c) x θ) B
      * x l =
    evalAtRoot (algebraMap F K ∘ c) (x ∘ e) (evalParamsAndVars (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      IsStandard (G^[4] g) 𝓜 (ArithBounds.FrameSpecialization.integerRelationIdeal c) ∧ 𝓜.W = W ∧
      WittPerturbations.IsFrameSolution 𝓜 (algebraMap F K ∘ c) (x ∘ e) (evalParamsAndVars (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        vanishesOnIdeal (ArithBounds.FrameSpecialization.integerRelationIdeal c) c'' → WittPerturbations.IsFrameSolution 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalParamsAndVars c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * evalParamsAndVars c'' (v' ∘ co) (den f) = evalParamsAndVars c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, evalParamsAndVars (algebraMap F K ∘ c) x h = 0 → evalParamsAndVars c'' (v' ∘ co) h = 0

def SpecializationBoundReduction : Prop := ArithBounds.FrameSpecialization.IndependentVariableSpecialization →
    ArithBounds.FrameSpecialization.RootRelationSpecialization → ∀ a
    G, AdmissibleGrowth a G →
    BoundedInverseAtRoot G → BoundedRelationPreservingSpecialization G

end ArithBounds.ProjectiveEstimates.WittBounds
