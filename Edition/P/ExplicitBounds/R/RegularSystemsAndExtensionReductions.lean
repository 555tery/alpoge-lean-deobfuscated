/- Reading edition
Defines lifting and reduction statements for regular polynomial systems and rational
pairs, together with bounded kernel vectors and transfer of polynomial relations under
specialization.
-/

import P.ExplicitBounds.D.DifferentialVolumeAndRankReduction

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.RationalExtensions
open ArithmeticCore ArithmeticCore.V _root_.StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def RegularSystemLift : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : ArithmeticCore.V.RationalPoint2 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → IsRegularSystemAt T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : ArithmeticCore.V.RationalPoint2 K' F),
      IsLocalPoint z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def RegularSystemVariableElimination : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), IsRegularSystemAt T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ IsRegularSystemAt (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def RationalPairAbove (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : EffectiveChain.TwoStageSystem (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.isRegularAt c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def ExtensionOfRationalPair : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : EffectiveChain.TwoStageSystem (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.IsBounded3 g → card τ ≤ g → S.isBounded2 g → RationalPairAbove X ω S c →
    ∃ (X' : GaussianRayAgreement) (ε : GaussianRayAgreement.Embedding3 X X'), ε.RealizesDifferentialGenerators ω ∧ X'.IsBounded3 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.CoordinateHeightBound h J → (∀ t, ht (ω t) ≤ h * J) → X'.CoordinateHeightBound h J) ∧
      ∀ e r, X'.ExceptionalOrLowHeightRelation e r → HasSmallPolynomialRelation e (S.freeCoordinates c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        hasSmallHeightRelation e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def RationalPairReduction : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : EffectiveChain.TwoStageSystem (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.isBounded2 g → RationalPairAbove X ω S c →
    (HasSmallPolynomialRelation g (S.freeCoordinates c (Sum.elim (X.z.val ∘ X.T) ω)) →
        X.ExceptionalOrLowHeightRelation g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : EffectiveChain.TwoStageSystem (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.isBounded2 (G g) ∧
          RationalPairAbove X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (hasSmallHeightRelation g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.ExceptionalOrLowHeightRelation g r ∨
      ∃ (S' : EffectiveChain.TwoStageSystem (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.isBounded2 (G g) ∧
          RationalPairAbove X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def ExtensionOrSmallerPair : Prop := ∀ (X : GaussianRayAgreement) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : EffectiveChain.TwoStageSystem (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.IsBounded3 g → X.CoordinateHeightBound g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.isBounded2 g →
  RationalPairAbove X ω S c → g ≤ g' → X.PolynomialBound (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.ExceptionalOrLowHeightRelation (G' g) (J / (g' + 1)) ∨ X.HasAdmissibleExtension G ω g (G' g) J ∨
      ∃ (S' : EffectiveChain.TwoStageSystem (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.isBounded2 (G' g) ∧
          RationalPairAbove X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.ArithmeticCore.V.GaussianRayBounds.RationalExtensions.BoundedKernelVector : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.ArithmeticCore.V.GaussianRayBounds.RationalExtensions.RegularCoordinateRelation : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, Bounded2 g (ρ i)) → IsRegularSystemAt T (fun i => subst p (ρ i)) x →
    ∀ l, hasSmallHeightRelation (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.ArithmeticCore.V.GaussianRayBounds.RationalExtensions.SpecializedRelationTransfer : Prop :=
  ∀ (X : GaussianRayAgreement) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.SizeAndSpecializationBounds g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, AlgOfSize2 g X.y (t k)) →
    hasSmallHeightRelation g r (X.z.val ∘ t) →
    hasSmallHeightRelation (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def UniversalAdmissiblePoint : Prop := ∃ X : GaussianRayAgreement, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J →
    X.AdmissibleSpecialization G g J

def PairExtensionOfRegularLift : Prop := DualDerivationsExist3 → RegularSystemLift → EffectiveChain.Field.RegularSystemOfSpecialisation
    → ∀ G G', Lift G G' →
  IsBounded3.BoxEstimates G → ExtensionOfRationalPair G'
def PairReductionOfVariableElimination : Prop := RegularSystemVariableElimination → ∀ G G', Lift G G' →
    ArithmeticCore.V.Vojta.QuotientHeightBound G →
    RationalPairReduction G'
def ExtensionOrReductionAssembly : Prop := ∀ G G', IteratedLift 1 G G' → ExtensionOfRationalPair G →
    RationalPairReduction G → ExtensionOrSmallerPair G G'
def RationalExtensionByDescent : Prop := ∀ G H G', IteratedLift 1 H G' → ExtensionOrSmallerPair G H →
    ArithmeticCore.V.GaussianRayBounds.BoundedRationalExtension G G'
def KernelBoundOfHeightEstimate : Prop := ∀ G G', Lift G G' → ArithmeticCore.V.Vojta.QuotientHeightBound G →
  ArithmeticCore.V.GaussianRayBounds.RationalExtensions.BoundedKernelVector G'
def CoordinateRelationOfKernelBound : Prop := ∀ G G', Lift G G' →
    ArithmeticCore.V.GaussianRayBounds.RationalExtensions.BoundedKernelVector G →
  ArithmeticCore.V.GaussianRayBounds.RationalExtensions.RegularCoordinateRelation G'
def RelationTransferOfCoordinateBound : Prop := ArithmeticCore.V.Verification.DualDerivationsExist2 →
    RationalHeights.ArithmeticFoundations.DerivationBasisExpansion →
  ∀ G G', Lift G G' → IsBounded3.BoxEstimates G → SpecializationHeightBounds G →
      ArithmeticCore.V.GaussianRayBounds.RationalExtensions.RegularCoordinateRelation G →
    ArithmeticCore.V.GaussianRayBounds.RationalExtensions.SpecializedRelationTransfer G'

end ArithBounds.DifferentialSpecialization.RationalExtensions
