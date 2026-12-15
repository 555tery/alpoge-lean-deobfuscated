/- Reading edition
Defines quantitative algebraic estimates over independent parameters and specifies how
successive growth lifts combine arithmetic, dependence, linear algebra and integrality
bounds.
-/

import P.Vojta.E.EffectiveGrowthAndPolynomialBounds

section

noncomputable section
namespace ArithmeticCore.V.Vojta
open MvPolynomial

structure IndependentParameterField : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] IndependentParameterField.field IndependentParameterField.charZero IndependentParameterField.fintype

def IndependentParameterField.StructuralData (E : IndependentParameterField) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize2 g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace IsBounded3
variable (G : ℕ → ℕ)

def ArithmeticSizeBounds : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (a b : E.K), AlgOfSize2 g E.y a → AlgOfSize2 g E.y b →
  AlgOfSize2 (G g) E.y (a + b) ∧ AlgOfSize2 (G g) E.y (a * b) ∧ AlgOfSize2 (G g) E.y (-a) ∧ AlgOfSize2 (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize2 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) E.y (m : E.K)

def QuotientAndDeterminantSizeBounds : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize2 g E.y (w l)) → QuotOfSize2 g w x → AlgOfSize2 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, AlgOfSize2 g E.y (M i j)) →
    AlgOfSize2 (G g) E.y M.det

def Count2 : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.StructuralData g z →
  Fintype.card E.τ < Fintype.card ι → HasSmallPolynomialRelation (G g) z

def BoundedAlgebraicDependence : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (z : ι →
    E.K), E.StructuralData g z →
  ¬ AlgebraicIndependent ℚ z → HasSmallPolynomialRelation (G g) z

def RelativeSimpleRelationBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ]
    [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.StructuralData g c → E.StructuralData g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def MonicPolynomialRootBound : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → UnivariateCoefficientBound g W → W.eval q = 0 → Bounded2 (G g) q

def ParameterFieldQuotientBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g →
    x ∈ gen E.y → AlgOfSize2 g E.y x →
  QuotOfSize2 (G g) E.y x

def CramerQuotientBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι :
    Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize2 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ AlgOfSize2 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize2 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def SpanBoundOverParameterExtension : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (L : IntermediateField ℚ E.K)
    (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.StructuralData g z → AlgOfSize2 g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize2 (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.StructuralData g w →
  AlgOfSize2 g E.y x → x ∈ gen w → QuotOfSize2 (G g) w x

def Span : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.StructuralData g c → E.StructuralData g z → AlgOfSize2 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize2 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def HasFiniteDegreeSteps : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (x : E.K), AlgOfSize2 g E.y x →
    ∃ P : MvPolynomial (Option E.τ) ℤ,
  Bounded2 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def DerivationSizeBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.StructuralData g (fun i => D (E.y i)) →
  AlgOfSize2 g E.y x → AlgOfSize2 (G g) E.y (D x)

def SpecialisationVanishingBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) (w : ι →
    E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize2 g E.y (w l)) → Bounded2 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ Bounded2 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises2 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def PolynomialFamilyDependenceBound : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, Bounded2 g (f o)) → HasSmallPolynomialRelation (G g) f

def AlgebraicSizeOfRegularRelation : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), IsRegularSystemAt T ρ x →
  HasSmallPolynomialRelation g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    AlgOfSize2 g (fun t : T => x t) (aeval x h)

def Unramified2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded2 g (ρ i)) → IsRegularSystemAt T ρ x →
    ∀ l, AlgOfSize2 (G g) (fun t : T => x t) (x l)

def BoundedLinearNormalization : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ]
    [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.StructuralData g c → E.StructuralData g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.StructuralData (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def MonicRelationDegreeBound : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.StructuralData g c → E.StructuralData g z → AlgOfSize2 g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize2 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def isNormalizedIntegral : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ →
    E.K) (w : ι → E.K),
  E.StructuralData g c → E.StructuralData g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize2 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def BoxEstimates : Prop := ArithmeticSizeBounds G ∧ QuotientAndDeterminantSizeBounds G ∧ BoundedAlgebraicDependence G ∧
    RelativeSimpleRelationBound G ∧ Quot G ∧ Span G ∧ HasFiniteDegreeSteps G ∧ DerivationSizeBound G ∧
  SpecialisationVanishingBound G ∧ Unramified2 G ∧ Integral G ∧ isNormalizedIntegral G

def ArithmeticBoundsOfLift : Prop := ∀ G G', Lift G G' → ArithmeticSizeBounds G'
def QuotientDetBoundsOfArithmetic : Prop := ∀ G G', IteratedLift 1 G G' → ArithmeticSizeBounds G → QuotientAndDeterminantSizeBounds G'
def CountOfLift : Prop := ∀ G G', Lift G G' → Count2 G'
def TranscendenceBoundOfLift : Prop := ∀ G G', Lift G G' → ArithmeticSizeBounds G → Count2 G → BoundedAlgebraicDependence G'
def RelativeRelationOfDependence : Prop := ∀ G G', Lift G G' → BoundedAlgebraicDependence G → RelativeSimpleRelationBound G'
def MonicRootBoundOfLift : Prop := ∀ G G', Lift G G' → MonicPolynomialRootBound G'
def ParameterQuotientOfMonicRootBound : Prop := ∀ G G', Lift G G' → MonicPolynomialRootBound G → ParameterFieldQuotientBound G'
def CramerBoundOfArithmeticAndDet : Prop := ∀ G G', Lift G G' → ArithmeticSizeBounds G →
    QuotientAndDeterminantSizeBounds G → CramerQuotientBound G'
def ParameterSpanOfCramerBound : Prop := ∀ G G', Lift G G' → ArithmeticSizeBounds G → CramerQuotientBound G →
    SpanBoundOverParameterExtension G'
def GeneratedFieldQuotientReduction : Prop := ∀ G G', Lift G G' → QuotientAndDeterminantSizeBounds G →
    BoundedAlgebraicDependence G → ParameterFieldQuotientBound G → SpanBoundOverParameterExtension G → Quot G'
def SpanOfLiftAndSizeBounds : Prop := ∀ G G', Lift G G' → ArithmeticSizeBounds G → QuotientAndDeterminantSizeBounds G →
    BoundedAlgebraicDependence G → CramerQuotientBound G → SpanBoundOverParameterExtension G → Quot G → Span G'
def SimpleRelationOfLift : Prop := ∀ G G', Lift G G' → HasFiniteDegreeSteps G'
def DerivationBoundOfSimpleRelation : Prop := ∀ G G', Lift G G' → ArithmeticSizeBounds G →
    QuotientAndDeterminantSizeBounds G → HasFiniteDegreeSteps G → DerivationSizeBound G'
def SpecialisationOfQuotientBound : Prop := ∀ G G', Lift G G' → QuotientAndDeterminantSizeBounds G → SpecialisationVanishingBound G'
def PolynomialDependenceOfCount : Prop := ∀ G G', Lift G G' → Count2 G → PolynomialFamilyDependenceBound G'
def RegularSystemBoundOfDependence : Prop := ∀ G G', Lift G G' → AlgebraicSizeOfRegularRelation →
    PolynomialFamilyDependenceBound G → Unramified2 G'
def NormalizationOfRelativeRelation : Prop := ∀ G G', IteratedLift 1 G G' → ArithmeticSizeBounds G →
    RelativeSimpleRelationBound G → BoundedLinearNormalization G'
def IntegralBoundOfNormalization : Prop := ∀ G G', Lift G G' → MonicRelationDegreeBound →
    QuotientAndDeterminantSizeBounds G → RelativeSimpleRelationBound G → Span G →
  BoundedLinearNormalization G → Integral G'
def PrimitiveElementOfRelativeRelation : Prop := ∀ G G', Lift G G' → QuotientAndDeterminantSizeBounds G →
    RelativeSimpleRelationBound G → isNormalizedIntegral G'

def SizeEstimatesOfThreeJumps : Prop := ArithmeticBoundsOfLift → QuotientDetBoundsOfArithmetic → CountOfLift →
    TranscendenceBoundOfLift → RelativeRelationOfDependence → MonicRootBoundOfLift → ParameterQuotientOfMonicRootBound →
  CramerBoundOfArithmeticAndDet → ParameterSpanOfCramerBound → GeneratedFieldQuotientReduction →
      SpanOfLiftAndSizeBounds → SimpleRelationOfLift → DerivationBoundOfSimpleRelation → SpecialisationOfQuotientBound →
      PolynomialDependenceOfCount → AlgebraicSizeOfRegularRelation → RegularSystemBoundOfDependence →
  NormalizationOfRelativeRelation → MonicRelationDegreeBound → IntegralBoundOfNormalization →
      PrimitiveElementOfRelativeRelation → ∀ G G', IteratedLift 3 G G' → BoxEstimates G'

end IsBounded3
end ArithmeticCore.V.Vojta
