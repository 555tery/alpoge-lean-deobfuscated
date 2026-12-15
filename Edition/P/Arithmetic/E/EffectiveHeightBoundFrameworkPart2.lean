/- Reading edition
Defines the explicit growth bounds, height inequality statements, integral derivation
models and the chain of reduction steps. Combines prerequisites and auxiliary estimates to
prove computable weak and strong effective height bounds.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

namespace ArithmeticCore.EffectiveDerivationBounds
def weakEffectiveBound : ℕ → ℕ := V.Vojta.jump2^[3] V.Main7.weakAckermannBound
def strongEffectiveBound : ℕ → ℕ := V.Vojta.jump2^[3] V.Main7.strongAckermannBound
end ArithmeticCore.EffectiveDerivationBounds

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights

def HeightInequalityWith (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), FormsBounded2 g P T m k f → (∀ i, P.IsLogForm2 m k (f i)) →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      Exceptional2 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IntegralDerivationModel (E : IndependentParameterField) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, AlgOfSize2 g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, AlgOfSize2 g E.y s → IsIntegral R (D s / s)

def ValuationDerivationBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def IntegralLogDerivCriterion (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def FinitelyGeneratedAlgebraic (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def LinearErrorHeightBound : Prop := HeightInequalityWith (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def ShiftedErrorHeightBound : Prop := HeightInequalityWith (growthValue G) fun g m d L => m * (L / d) + G (g + d)
def LinearErrorLangBound : Prop :=
  LangBound2 (fun _ P m f => ∀ i, P.IsLogForm2 m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def ShiftedErrorLangBound : Prop :=
  LangBound2 (fun _ P m f => ∀ i, P.IsLogForm2 m 0 (f i)) G (growthValue G) fun g d L => G g * (L / d) + G (g + d)
def GaussianRankBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  PairBounded2 g P T → (∀ i, P.IsLogForm2 m k (f i)) → HasBoundedGaussianWitness (G g) P m k f

def AlgebraicClosureModelStep : Prop := ∀ (E : IndependentParameterField) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.StructuralData g c → IntegralDerivationModel E O (gen c) (G g) ξ R →
    ∃ R', IntegralDerivationModel E O {x | IsAlgebraic (gen c) x} g ξ R'
def TranscendentalModelStep : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.StructuralData g c →
    Transcendental (gen (c ∘ some)) (c none) → IntegralDerivationModel E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ AlgOfSize2 (G g) E.y (c none - α) ∧
        IntegralDerivationModel E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def TranscendenceBasisModel : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, AlgOfSize2 (G g) E.y (ξ j)) ∧ IntegralDerivationModel E O Set.univ g ξ R
def UnitLogDerivIntegral : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, AlgOfSize2 g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      DerivativeGrowthOnSizedElements E O False D Set.univ (G g) → D u / u ∈ O

def PoleToCriterion : Prop := LogJacobianBounds.PoleValuationExistence → ValuationDerivationBound → IntegralLogDerivCriterion FinitelyGeneratedAlgebraic
def CriterionDropFiniteness : Prop := IntegralLogDerivCriterion FinitelyGeneratedAlgebraic → IntegralLogDerivCriterion fun _ _ _ _ => True
def CriterionToClosureStep : Prop := (IntegralLogDerivCriterion fun _ _ _ _ => True) → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G →
  MinimalPolynomialSizeBound G → AlgebraicClosureModelStep G'
def TranscendentalStepExtension : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → BoundedGeneratorFactorization G → TranscendentalModelStep G'
def BasisModelConstruction : Prop := ∀ G G', IteratedLift 1 G G' → Size2.BoxEstimates G → AlgebraicClosureModelStep G → TranscendentalModelStep G → TranscendenceBasisModel G'
def UnitLogDerivStep : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → (IntegralLogDerivCriterion fun _ _ _ _ => True) →
  ∀ G, TranscendenceBasisModel G → UnitLogDerivIntegral G
def GaussianRankStep : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  BoundedAlgebraicElementCount G → AlgebraicDerivativeGrowthBound G → UnitLogDerivIntegral G → GaussianRankBound G'
def HeightResultsTransfer : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → GaussianRankBound G →
  (ImportedPairHeightWith L → LinearErrorHeightBound G') ∧ (chartBoundsStatement L → ShiftedErrorHeightBound G') ∧
    (ImportedLangVojtaWith L → LinearErrorLangBound G') ∧ (ImportedSharpLangVojtaWith L → ShiftedErrorLangBound G')

structure CountingPrerequisites : Prop where
  pole : LogJacobianBounds.PoleValuationExistence
  dual : LogJacobianBounds.DualDerivationsExist2
  ext : LogJacobianBounds.DerivationBasisExtensionality
  alg_of_size_finite_card_le2 : AlgebraicSizeCountReduction
  root : HeightTransferFromBoxEstimates
  minpoly : MinimalPolynomialSizeReduction
  factor : GeneratorFactorizationReduction
  logDeriv6 : ∀ G G', IteratedLift 1 G G' → Size2.BoxEstimates G → AlgebraicRootSizeBound G → MinimalPolynomialSizeBound G → AlgebraicDerivativeGrowthBound G'
  hRegular41 : GrowthAmplificationComputable

structure AuxiliaryParameterEstimates : Prop where
  place : ValuationDerivationBound
  finite : PoleToCriterion
  pole : CriterionDropFiniteness
  logDeriv6 : CriterionToClosureStep
  simple : TranscendentalStepExtension
  model : BasisModelConstruction
  unit : UnitLogDerivStep
  hInitialCondition3 : GaussianRankStep
  effective_height_results : HeightResultsTransfer

variable {G} in
theorem two_jump_valuation_witness (k : CountingPrerequisites) (s : AuxiliaryParameterEstimates) (h₀ : Good G) (additionLawsExistIff : HoldsAbove G Size2.BoxEstimates) :
    HoldsAbove (jump2 (jump2 G))^[99 ^ 1] GaussianRankBound := by
  replace additionLawsExistIff : HoldsAbove G^[99 ^ 0] Size2.BoxEstimates := additionLawsExistIff
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have hNormLeR := s.pole (s.finite k.pole s.place)
  have ce := h₀.holds_above_succ_of_lift 0 fun _ h => k.alg_of_size_finite_card_le2 _ _ h
  have isAscending := h₀.holds_above_succ_of_lift 0 fun _ h => k.root _ _ h (additionLawsExistIff.at h₀ 0)
  have m768693 := h₀.holds_above_succ_of_lift 0 fun _ h => k.minpoly _ _ h (additionLawsExistIff.at h₀ 0)
  have fa := h₀.holds_above_succ_of_lift 1 fun _ h => k.factor _ _ h (additionLawsExistIff.at h₀ 1) (isAscending.at h₀ 1)
  have al := h₀.holds_above_succ_of_lift 1 fun _ h => s.logDeriv6 hNormLeR _ _ h (additionLawsExistIff.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have stateLabels := h₀.holds_above_succ_of_lift 2 fun _ h => s.simple _ _ h (additionLawsExistIff.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have normExponent := h₁.holds_above_jump_of_iterated_lift fun _ h => s.model _ _ h ((additionLawsExistIff.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((stateLabels.next h₀).at h₁ 0)
  have exists_fourth_roots := h₁.holds_above_jump_of_iterated_lift fun _ h => k.logDeriv6 _ _ h ((additionLawsExistIff.next h₀).at h₁ 0) ((isAscending.next h₀).at h₁ 0)
    ((m768693.next h₀).at h₁ 0)
  exact h₂.holds_above_succ_of_lift 0 fun _ h => s.hInitialCondition3 k.dual k.ext _ _ h (((additionLawsExistIff.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (exists_fourth_roots.at h₂ 0) (s.unit k.dual k.ext hNormLeR _ (normExponent.at h₂ 0))

variable {G} in
theorem two_jump_atlas_bounds (k : CountingPrerequisites) (s : AuxiliaryParameterEstimates) (h₀ : Good G) (additionLawsExistIff : HoldsAbove G Size2.BoxEstimates) : GaussianRankBound (jump2^[3] G) ∧
    (ImportedPairHeightWith (jump2 G) → LinearErrorHeightBound (jump2^[3] G)) ∧ (chartBoundsStatement (jump2 G) → ShiftedErrorHeightBound (jump2^[3] G)) ∧
    (ImportedLangVojtaWith (jump2 G) → LinearErrorLangBound (jump2^[3] G)) ∧
    (ImportedSharpLangVojtaWith (jump2 G) → ShiftedErrorLangBound (jump2^[3] G)) := by
  have fr := two_jump_valuation_witness k s h₀ additionLawsExistIff
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.jump2
  have low := h₁.le_jump
  have h₂ := h₁.jump2
  generalize jump2 (jump2 G) = H at fr low h₂
  exact ⟨fr _ (h₂.iterate_le_of_le_ninety_nine (by norm_num)),
    s.effective_height_results _ _ _ (h₂.lift_of_iterate_bound 1 (h₂.iterate_le_of_le_ninety_nine (by norm_num)))
      (fun b => (low b).trans (h₂.projective_bound_le_discr_factor (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def ExplicitInequalities2 : Prop := (Computable weakEffectiveBound ∧ GaussianRankBound weakEffectiveBound ∧ LinearErrorHeightBound weakEffectiveBound ∧ LinearErrorLangBound weakEffectiveBound) ∧
  Computable strongEffectiveBound ∧ ShiftedErrorHeightBound strongEffectiveBound ∧ ShiftedErrorLangBound strongEffectiveBound

theorem explicit_atlas_bounds_holds (k : CountingPrerequisites) (s : AuxiliaryParameterEstimates) (weak : ComputableHeightAndCountBounds) (sharp_inequalities_and_all_degrees : EffectiveHeights.AbcCriteria) (w : WeakExplicitBoundStatement) (e : StrongExplicitBoundStatement) :
    ExplicitInequalities2 := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (jump2^[3] H) := fun h =>
    k.hRegular41 _ (k.hRegular41 _ (k.hRegular41 _ h))
  have a := two_jump_atlas_bounds k s w.1 fun _ h => (w.2.2 _ h).height_bounds_of_growth_lift.1
  have b := two_jump_atlas_bounds k s e.1 fun _ h => (e.2.2 _ h).weak.height_bounds_of_growth_lift.1
  unfold ComputableHeightAndCountBounds weakAckermannJump at weak
  unfold EffectiveHeights.AbcCriteria sharpHeightConstant at sharp_inequalities_and_all_degrees
  unfold ExplicitInequalities2 weakEffectiveBound strongEffectiveBound
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 sharp_inequalities_and_all_degrees.2.1, b.2.2.2.2 sharp_inequalities_and_all_degrees.2.2⟩

end ArithmeticCore.EffectiveDerivationBounds
