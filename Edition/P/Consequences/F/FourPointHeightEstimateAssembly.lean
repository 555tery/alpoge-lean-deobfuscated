/- Reading edition
Combines a uniform ideal height estimate with product estimates and exceptional set
reductions to obtain a bound for rational points at rational distances from four fixed
points.
-/

module
public import P.Consequences.C.ConjugateProductsAndFourPointDistances
public import P.Consequences.I.IteratedGrowthBoundAssembly
public import P.Consequences.V.VojtaTypeBoundsForGenericPoints

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module StatementData ArithmeticCore.V.Vojta

def UniformIdealHeightEstimate (G : ℕ → ℕ) : Prop := SubsetPlaceVojtaBound G fun g d => G (g + d)

def DistinctPointProductHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ QuadraticModelGenusFormula.normalizedLogHeight
          (PairHeightReductions2.restrictedReciprocalDifferences A e x) + G g

def PointProductHeightReduction : Prop := ∀ G G', Lift G G' → LogHeightLeSumCoordinateHeights2 → DistinctPointProductHeightBound G'

def DualNumberProductReduction : Prop :=
  ∀ G G', Lift G G' → LogHeightLeSumCoordinateHeights2 → BoundedNonunitPrimeSupport → BoundedIntegralMinpolyMultiple G →
      DistinctPointProductHeightBound G →
    UniformIdealHeightEstimate G → TwoVariableHeightBound G'

def TwentyPointConfigurationExists : Prop := ∃ g S p, TwentyPointConfiguration g S p

theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional2 e t)
    (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, h₀, hb, hWitness⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hWitness⟩

theorem uniform_ideal_height_of_envelope {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : SubsetPlaceVojtaBound B C)
    {G : ℕ → ℕ} (hG : ∀ b, uniformParameterBound (fun e _ d _ => B e + C e d) b ≤ G b) : UniformIdealHeightEstimate G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => exceptional_mono h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((le_uniform_parameter_bound (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((le_uniform_parameter_bound (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem four_point_bound_of_ideal_height (hInitial17 : RationalCastHeightComparison) (hBaseStep6 : BoundedNonunitPrimeSupport)
    (hInitialStep4 : IntegralMinpolyMultipleLift) (hLiftGrowth : BivariateSubstitutionLift)
    (hSetup15 : RationalCurveExceptionalLift) (hFirstTransfer : LogHeightLeSumCoordinateHeights2)
    (hTransfer39 : PointProductHeightReduction) (hSecondTransfer : DualNumberProductReduction)
    (hReduction37 : SquareProductBoundFromPrimeSupport)
    (hComparison40 : ConjugateHeightFromProductBounds) (hIteration : ExceptionalDescentReduction)
    (hConclusion10 : RationalFourPointReduction)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : SubsetPlaceVojtaBound B C) :
    RationalFourPointExceptionalBound (twelveTermAbsSum fun e _ d _ => B e + C e d) := by
  have hG := envelope_is_growth_function fun e _ d _ => B e + C e d
  have l₀ := lift_between_iterated_jumps hG (by norm_num : 0 < 1)
  have l₁ := lift_between_iterated_jumps hG (by norm_num : 1 < 2)
  have l₂ := lift_between_iterated_jumps hG (by norm_num : 2 < 3)
  have a₂ := hSecondTransfer _ _ l₁ hFirstTransfer hBaseStep6 (hInitialStep4 _ _ l₀)
    (hTransfer39 _ _ l₀ hFirstTransfer)
    (uniform_ideal_height_of_envelope h (le_growth_iterate6 hG 1))
  exact hConclusion10 _ _ (lift_between_iterated_jumps hG (by norm_num : 3 < 12)) hInitial17
    (hComparison40 _ _ l₂ a₂ (hReduction37 _ _ l₁ hBaseStep6))
    (hIteration _ _ l₂ hInitial17 (hLiftGrowth _ _ l₁)
      (hSetup15 _ _ l₁))

end ArithmeticResults.HomogeneousMap
