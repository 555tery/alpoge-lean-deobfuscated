/- Reading edition
Defines an algebraically independent field-tuple structure and twelve effective size-bound
predicates covering arithmetic, determinants, algebraic dependence, linear systems,
derivations, elimination, regular systems, integrality, and primitive elements.
-/

import P.Vojta.E.EffectivePolynomialSizePredicates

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

namespace Size2
variable (G : ℕ → ℕ)

def ArithmeticSizeBounds : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (a b : E.K), AlgOfSize2 g E.y a → AlgOfSize2 g E.y b →
  AlgOfSize2 (G g) E.y (a + b) ∧ AlgOfSize2 (G g) E.y (a * b) ∧ AlgOfSize2 (G g) E.y (-a) ∧
      AlgOfSize2 (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize2 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) E.y (m : E.K)

def QuotientAndDeterminantSizeBounds : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize2 g E.y (w l)) → QuotOfSize2 g w x →
      AlgOfSize2 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, AlgOfSize2 g E.y (M i j)) →
    AlgOfSize2 (G g) E.y M.det

def ExceptionalFamily : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.StructuralData g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional2 (G g) z

def RelativeSimpleRelationBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.StructuralData g c → E.StructuralData g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      Bounded2 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def BoundedLinearSolution : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize2 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      AlgOfSize2 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize2 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def Quot : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.StructuralData g w →
  AlgOfSize2 g E.y x → x ∈ gen w → QuotOfSize2 (G g) w x

def Span : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.StructuralData g c → E.StructuralData g z → AlgOfSize2 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize2 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def HasFiniteDegreeSteps : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (x : E.K), AlgOfSize2 g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  Bounded2 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def DerivationSizeBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.StructuralData g (fun i => D (E.y i)) →
  AlgOfSize2 g E.y x → AlgOfSize2 (G g) E.y (D x)

def SpecialisationVanishingBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize2 g E.y (w l)) → Bounded2 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      Bounded2 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises2 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def Unramified2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded2 g (ρ i)) →
      IsRegularSystemAt T ρ x →
    ∀ l, AlgOfSize2 (G g) (fun t : T => x t) (x l)

def Integral : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.StructuralData g c → E.StructuralData g z → AlgOfSize2 g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize2 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def isNormalizedIntegral : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.StructuralData g c → E.StructuralData g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize2 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def BoxEstimates : Prop := ArithmeticSizeBounds G ∧ QuotientAndDeterminantSizeBounds G ∧ ExceptionalFamily G ∧
    RelativeSimpleRelationBound G ∧ Quot G ∧ Span G ∧
    HasFiniteDegreeSteps G ∧ DerivationSizeBound G ∧
  SpecialisationVanishingBound G ∧ Unramified2 G ∧ Integral G ∧ isNormalizedIntegral G

end Size2
end ArithmeticCore.V.Vojta
