/- Reading edition
Defines two effective specialization height estimates and combines size, point extension
and root height estimates to obtain bounded polynomial representatives controlling
specialization heights.
-/

module
public import P.Vojta.T.TopLevelAssemblyOfImportedInputs
public import P.Vojta.T.ThreeExceptionalHeightInequalities

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Lang2
open StatementData NumberField Height MvPolynomial Module

def SpecializationHeightWithDiscriminant (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : importedCharts.PeriodRepresentation P m 0 f),
    PairBounded2 g P T → PeriodRepresentationSized g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize2 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.truncCount2 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NormalizedSpecializationHeightBound (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : importedCharts.PeriodRepresentation P m 0 f),
    PairBounded2 g P T → PeriodRepresentationSized g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize2 g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      Specialises2 P.x y → Exceptional2 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.truncCount2 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def ImplicitDerivativeHeightBound : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), UnivariateCoefficientBound g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def PolynomialSectionHeightBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  PairBounded2 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, QuotOfSize2 g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, Bounded2 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def ImplicitDerivativeHeightFromQuotient : Prop := ∀ G G', Lift G G' → QuotientHeightBound G → ImplicitDerivativeHeightBound G'
def CoordinateHeightReduction2 : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → Field.finiteFamilyBounds G → ImplicitDerivativeHeightBound G →
  PolynomialSectionHeightBound G'
def SpecializationHeightFromSections : Prop := ∀ G G', Lift G G' → PolynomialSectionHeightBound G → PeriodHeightTruncatedCountBound G (growthValue G) → SpecializationHeightWithDiscriminant G' (growthValue G')
def NormalizedHeightFromSections : Prop := ∀ G G', Lift G G' → PolynomialSectionHeightBound G → Main7.chartBoundsStatement G G → NormalizedSpecializationHeightBound G' G'
def UnboundedConductorFromHeight : Prop := ∀ e C, SpecializationHeightWithDiscriminant e C → UnboundedSpecializationConductor

theorem section_height_bound_holds_above (size : SizeBoundsOfThreeJumps) (height : QuotientHeightBoundOfLift) (point : Field.BoundedQuotientSpecialization) (root : ImplicitDerivativeHeightFromQuotient)
    (sections : CoordinateHeightReduction2) {G : ℕ → ℕ} (h : Good G) : HoldsAbove (jump2 (jump2^[3] G)) PolynomialSectionHeightBound := by
  have la : HoldsAbove (jump2^[3] G) Size2.BoxEstimates := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.jump_iterate_step_bounded 3
  generalize jump2^[3] G = H at la h₃
  replace la : HoldsAbove H^[99 ^ 0] Size2.BoxEstimates := la
  have he := h₃.holds_above_succ_of_lift 0 fun _ h' => height _ _ h'
  have hPoint := h₃.holds_above_succ_of_lift 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have hRoot := h₃.holds_above_succ_of_lift 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.holds_above_succ_of_lift 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (hPoint.at h₃ 2) (hRoot.at h₃ 2)).next h₃

end ArithmeticCore.V.Vojta.Lang2
