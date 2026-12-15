/- Reading edition
Defines effective specialisation, derivation frame and valuation estimates, together with
reductions combining local bounds into arithmetic height statements.
-/

module
public import P.Consequences.L.LogFormHeightAndProximityStatements
public import P.Consequences.G.GenericFramesAndHeightReductions
public import P.Consequences.P.ProductCompatibilityBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2 ArithmeticCore.V ArithmeticCore.V.Vojta

def PolynomialOfSize (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def combinedParameters {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def importedLogForms.GenericFrame.DataAndLawsOfSize {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.GenericFrame o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, PolynomialOfSize g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (combinedParameters c U ξ T) ∧ (∀ j, AlgOfSize2 g (fun j : U => c j) (c j)) ∧
    ∀ l, AlgOfSize2 g (combinedParameters c U ξ T) (ξ l) ∧ ∀ i, AlgOfSize2 g (combinedParameters c U ξ T) (Φ.D i (ξ l))

def HasFiniteFieldModel (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : ArithmeticCore.V.RationalPoint2 K F) : Prop :=
  ∀ a, AlgOfSize2 g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def BoundedSpecialisationLifting : Prop :=
  ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.StructuralData g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), Specialises2 w w' →
      aeval w' h ≠ 0 → ∃ z : ArithmeticCore.V.RationalPoint2 E.K F, HasFiniteFieldModel g E.y z ∧ ∀ l, z.val (w l) = w' l

def BoundedRelationsGiveSpecialisation : Prop :=
  ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.StructuralData g w →
      ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, Bounded2 (G g) h → aeval w h = 0 → aeval x h = 0) → Specialises2 w x

def IntegralElementAbsoluteValueBound : Prop :=
  ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι →
      E.K) (f : E.K), E.StructuralData g c →
    E.StructuralData g y → AlgOfSize2 g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : ArithmeticCore.V.RationalPoint2 E.K F), HasFiniteFieldModel (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, QuotOfSize2 (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def importedLogForms.localHeightAllowance {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.boundaryCount2 x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def BoundedFrameExistence : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.IsGenericPoint2 o ξ →
      ∃ (Φ : ω.GenericFrame o ξ) (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize (G g) (fun _ : Unit => θ) ∅ T

def LogDerivativeHeightBound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GenericFrame o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 K F), HasFiniteFieldModel (G g)
        (combinedParameters c U ξ T) z → ∀ a b,
      placeLogSum (B := Option {β : K × Fin Φ.n // AlgOfSize2 g (combinedParameters c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.localHeightAllowance G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def BoundedLogDerivativeOutsideRing : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GenericFrame o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize g c U T → ω.HasRegularRatioDerivatives o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, PolynomialOfSize g c (σ i)) → ω.HasValuationDerivativeWitness o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, AlgOfSize2 (G g) (combinedParameters c U ξ T) u ∧ Φ.D i u / u ∉ O

def BoundedUnitDerivativeOutsideRing : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GenericFrame o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, AlgOfSize2 g (combinedParameters c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), SpecializesPolynomialRelations k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, AlgOfSize2 (G g) (combinedParameters c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def HomogeneousLocalHeightBound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GenericFrame o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize g c U T → ω.HasRegularRatioDerivatives o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, PolynomialOfSize g c (σ i)) → ω.HasValuationDerivativeWitness o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 K F), HasFiniteFieldModel (G g)
        (combinedParameters c U ξ T) z → ∀ V : Finset (FinitePlace F),
      placeLogHeightRatioSum e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.localHeightAllowance G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def ChartLocalHeightBound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GenericFrame o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, AlgOfSize2 g (combinedParameters c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), SpecializesPolynomialRelations k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 K F), HasFiniteFieldModel (G g)
        (combinedParameters c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.localHeightAllowance G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def RadicalSectionExcessBound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GenericFrame o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.DataAndLawsOfSize g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, PolynomialOfSize g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 K F), HasFiniteFieldModel (G g)
        (combinedParameters c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.localHeightAllowance G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def PolynomialDerivativeExpansion : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.IsGenericPoint2 o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.InChart2 b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.value2 a b x D * aeval x (d a l)

def BoundedAlgebraicSizeCount : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedSpecialisationLifting G'
def NormalizationToSpecialisation : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G →
    Size2.IntegralNormalization2 G → BoundedRelationsGiveSpecialisation G'
def SpecializedRootBound : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → IntegralElementAbsoluteValueBound G'
def DeriveBoundedFrameExistence : Prop := GenericFrameExistence → ∀ G G', Good G → QuantitativeInputs G →
    BoundedGenericLift G G' → BoundedFrameExistence G'
def DeriveLogDerivativeHeightBound : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → LogDerivativeHeightBound G'
def DeriveLogDerivativeEscape : Prop := ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' →
    QuantitativeInputs G → BoundedRelationsGiveSpecialisation G → BoundedGenericLift G G' →
    BoundedLogDerivativeOutsideRing G''
def DeriveUnitDerivativeEscape : Prop := ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' →
    QuantitativeInputs G → BoundedRelationsGiveSpecialisation G → BoundedGenericLift G G' →
    BoundedUnitDerivativeOutsideRing G''
def CoordinateDataReduction : Prop :=
  ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → IntegralElementAbsoluteValueBound G → LogDerivativeHeightBound G →
      BoundedLogDerivativeOutsideRing G → HomogeneousLocalHeightBound G'
def FinitePlaceUnitReduction : Prop :=
  ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → IntegralElementAbsoluteValueBound G → LogDerivativeHeightBound G →
      BoundedUnitDerivativeOutsideRing G → ChartLocalHeightBound G'
def FinitePlaceHeightBound : Prop :=
  ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → LogDerivativeHeightBound G → ChartLocalHeightBound G → RadicalSectionExcessBound G'
def AssembleEffectiveHeightBounds : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G →
    BoundedSpecialisationLifting G → BoundedFrameExistence G → HomogeneousLocalHeightBound G →
  ChartLocalHeightBound G → RadicalSectionExcessBound G → UniformCosetOrHeightBound G (growthValue G) →
  SinglePolynomialHeightBound G' (growthValue G') ∧ PolynomialFamilyHeightBound G' (growthValue G')
def DerivePolynomialDerivativeExpansion : Prop := ClosedSubgroupFiniteIndexModel → GenericFrameExistence → PolynomialDerivativeExpansion
def EmptyBoundaryProximityReduction : Prop := PolynomialDerivativeExpansion → ∀ G G' G'', IteratedLift 1 G G' →
    IteratedLift 1 G' G'' → QuantitativeInputs G →
  BoundedGenericLift G G' → BoundedUniversalPoint G → BoundedDifferentialBasis G → BoundedIntegralApproximation G →
      SpecialisedCoordinateHeightBound G → BoundedSpecialisationLifting G →
  HomogeneousLocalHeightBound G → EmptyBoundaryProximityBound G'' (growthValue G'')
def GenericFrameReduction : Prop := GenericFrameExistence → EmptyBoundaryDerivativeRegularity

end ArithmeticResults.LogCotangent2
