/- Reading edition
States quantitative interfaces for bounded kernels, regular system elimination, factor
height bounds, bounded monic generators, inverses at roots and effective point models,
plus implications chaining them through forward steps.
-/

module
public import P.Vojta.L.LaurentFrameFrobeniusDecompositions
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.E.EffectiveSpecializationHeightReductions
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.WittConstruction ArithmeticCore.V.Derivations2
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def boundedLinearSolution : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ) (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, Bounded2 g (A m l)) → (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, Bounded2 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0

def boundedAlgebraicRelation : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K] [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded2 g (ρ i)) → Bounded2 g h → IsRegularSystemAt T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded2 (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0

def divisorHeightBound : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def BoundedCoefficientExtension {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F) (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def EffectiveMonicGeneratorExists : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a → card γ ≤ g →
  (∀ i, Bounded2 g (ρ i)) → IsRegularSystemAt (Finset.univ.map e) (fun i => subst c (ρ i)) x → AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      BoundedCoefficientExtension c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded2 (G g) θ ∧ UnivariateCoefficientBound (G g) W ∧ UnivariateCoefficientBound (G g) B ∧
      (∀ l, UnivariateCoefficientBound (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := evaluationHom2 c'' x θ
      evalCoeffPoly c'' (x ∘ e) ϑ W = 0 ∧ IsMinimalForEvaluation c'' (x ∘ e) ϑ W ∧ evalCoeffPoly c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalCoeffPoly c'' (x ∘ e) ϑ B * x l = evalCoeffPoly c'' (x ∘ e) ϑ (A l)

def BoundedInverseAtRoot : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → UnivariateCoefficientBound g W → UnivariateCoefficientBound g b → evalCoeffPoly c t ϑ W = 0 →
  IsMinimalForEvaluation c t ϑ W → evalCoeffPoly c t ϑ b ≠ 0 → ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    Bounded2 (G g) q ∧ UnivariateCoefficientBound (G g) b' ∧ evaluationHom2 c t q ≠ 0 ∧ evaluationHom2 c t q = evalCoeffPoly c t ϑ b' * evalCoeffPoly c t ϑ b

def boundedHeightSpecialization : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded2 g (ρ i)) →
  IsRegularSystemAt (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ evaluationHom2 c x (num f) ≠ 0 ∧ evaluationHom2 c x (den f) ≠ 0) →
    HasBoundedRelation (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : ImportedModel γ' s Φ Unit) (c' : γ' → F) (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), BoundedCoefficientExtension c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      IsStandard (G g) 𝓜 (differenceChartEquations c') ∧ IsPoint2 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), VanishesOnIdeal (differenceChartEquations c') c'' →
        IsPoint2 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evaluationHom2 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * evaluationHom2 (c'' ∘ j) (v' ∘ co) (den f) = evaluationHom2 (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, Bounded2 g h → evaluationHom2 c x h = 0 → evaluationHom2 (c'' ∘ j) (v' ∘ co) h = 0

def algebraicRelationFromLinearSolutions : Prop := ∀ a G G', ForwardStep a G G' → boundedLinearSolution G → boundedAlgebraicRelation a G'
def divisorHeightFromRootHeight : Prop := ∀ a G G', ForwardStep a G G' → Lang2.ImplicitDerivativeHeightBound G → QuotientHeightBound G → divisorHeightBound a G'
def EffectiveMonicRelation : Prop := ∀ a G G', ForwardStep a G G' → QuotientHeightBound G → boundedAlgebraicRelation a G → divisorHeightBound a G → EffectiveMonicGeneratorExists a G'
def boundedSpecializationStep : Prop := RegularSystemExtension → IndependentRelationsSpecialize → FrameRelationsSpecialize → ∀ a G G', ForwardStep a G G' → QuotientHeightBound G →
  boundedAlgebraicRelation a G → EffectiveMonicGeneratorExists a G → BoundedInverseAtRoot G → boundedHeightSpecialization a G'

end ArithmeticCore.V.FourPointHypotheses
