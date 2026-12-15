/- Reading edition
Defines formal, analytic, and theta section hypotheses and combines them to bound either
subgroup size or the size of a primitive integral projection.
-/

module
public import P.Consequences.E.EllipticTorsionBoundHypotheses
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory
open MvPowerSeries IsLocalRing Module

abbrev BivariatePowerSeries (R : Type) : Type := MvPowerSeries (Fin 2) R

def directionalDeriv3 (v : Fin 2 → ℂ) (F : BivariatePowerSeries ℂ) : BivariatePowerSeries ℂ := ∑ i, v i • pderiv i F

def mixedPartial (μ : Fin 2 →₀ ℕ) (F : BivariatePowerSeries ℂ) : BivariatePowerSeries ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : BivariatePowerSeries ℂ) : BivariatePowerSeries (BivariatePowerSeries ℂ) := fun μ =>
    (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • mixedPartial μ F

def PowerSeriesOrderCriteria : Prop := ∀ (F : BivariatePowerSeries ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔
    ∀ v, ∀ k < T, constantCoeff ((directionalDeriv3 v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ T)

def FormalDerivativeIdealDichotomy : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : BivariatePowerSeries ℂ) (T : ℕ) (U : Γ →
    BivariatePowerSeries (BivariatePowerSeries ℂ)) (g : κ → BivariatePowerSeries ℂ)
  (f : Γ → κ → BivariatePowerSeries ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((directionalDeriv3 v)^[k] (mixedPartial μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (BivariatePowerSeries ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def FilteredAlgebraMultiplicityBound : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ →
    B →ₐ[ℂ] BivariatePowerSeries ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → BivariatePowerSeries ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (BivariatePowerSeries ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def entireFunctions : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def partialDeriv (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def taylorSeries3 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : BivariatePowerSeries ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (partialDeriv 0)^[μ 0] ((partialDeriv 1)^[μ 1] f) x

def EntireJetLaws : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : entireFunctions →ₐ[ℂ] BivariatePowerSeries ℂ, Function.Injective ι ∧
    ∀ f, ι f = taylorSeries3 x f) ∧
  ∀ f ∈ entireFunctions, (∀ i, partialDeriv i f ∈ entireFunctions ∧ taylorSeries3 x (partialDeriv i f) = pderiv i (taylorSeries3 x f)) ∧
    (∀ y, taylorSeries3 x (fun z => f (z + y)) = taylorSeries3 (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((directionalDeriv3 v)^[k] (taylorSeries3 x f))

def FormalTranslationFactorization : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ entireFunctions → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ entireFunctions ∧ h i ∈ entireFunctions) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : BivariatePowerSeries (BivariatePowerSeries ℂ), IsUnit U' ∧ shift (taylorSeries3 x₀ f) * U' = ∑ i,
        C (taylorSeries3 0 (g i)) * map C (taylorSeries3 x (h i))

structure IsLatticeTheta (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def IsThetaSection (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def thetaProductSpace (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, IsThetaSection Λ η N u ∧ IsThetaSection Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def LatticeThetaExists : Prop := ∀ Λ : PeriodPair, ∃ η θ, IsLatticeTheta Λ η θ

def SectionZeroBound : Prop := ∀ (Λ : PeriodPair) η θ, IsLatticeTheta Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  IsThetaSection Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def SectionSpaceLaws : Prop := ∀ (Λ : PeriodPair) η θ, IsLatticeTheta Λ η θ → ∀ N : ℕ, (∀ f ∈ thetaProductSpace Λ η N,
    f ∈ entireFunctions ∧
    ∀ z i, IsThetaSection Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', thetaProductSpace Λ η N * thetaProductSpace Λ η N' ≤ thetaProductSpace Λ η (N + N')) ∧
      Module.rank ℂ (thetaProductSpace Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def WeightedTranslationExpansion : Prop := ∀ (Λ : PeriodPair) η θ, IsLatticeTheta Λ η θ → ∀ (N : ℕ) (Γ :
    Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ thetaProductSpace Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ entireFunctions ∧ h i ∈ thetaProductSpace Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def ThetaProductJetInterpolation : Prop := ∀ (Λ : PeriodPair) η θ, IsLatticeTheta Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ thetaProductSpace Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → BivariatePowerSeries ℂ, ∃ h ∈ thetaProductSpace Λ η n, ∀ γ, (M : ℕ∞) ≤ (taylorSeries3 (x γ) h - y γ).order

def HasUnitTranslationFactors (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ entireFunctions, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def ProjectedPointCountBound (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def SectionMultiplicityDichotomy : Prop := ∀ (Λ : PeriodPair) η θ, IsLatticeTheta Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 →
    ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ thetaProductSpace Λ η N, f ≠ 0 → HasUnitTranslationFactors P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (taylorSeries3 x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ ProjectedPointCountBound Λ P T (2 * N)

def torsionSubgroupLifts {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - torsionLift Λ (a i) ∈ Λ.lattice}

def TorsionSectionConstruction : Prop := ∀ (Λ : PeriodPair) η θ, IsLatticeTheta Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, torsionDirectionalDeriv Λ c v k = 0) →
    ∃ f ∈ thetaProductSpace Λ η (p ^ 2), f ≠ 0 ∧ HasUnitTranslationFactors (torsionSubgroupLifts Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def IntegralProjectionBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2)
    (Fin 2) (ZMod p))) (T n : ℕ),
  HasOnlyIntegralLatticeMultipliers Λ → 1 ≤ T → ProjectedPointCountBound Λ (torsionSubgroupLifts Λ A) T n →
      ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def TorsionDistinctModuloLattice : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  torsionLift Λ a - torsionLift Λ b ∈ Λ.lattice → a = b

def FormalDichotomyFromOrder : Prop := PowerSeriesOrderCriteria → FormalDerivativeIdealDichotomy
def MultiplicityCountFromOrder : Prop := PowerSeriesOrderCriteria → FilteredAlgebraMultiplicityBound
def FormalTranslationFromJets : Prop := EntireJetLaws → FormalTranslationFactorization
def ThetaProductPropertiesOfThetaBounds : Prop := SectionZeroBound → SectionSpaceLaws
def TranslationFromSectionLaws : Prop := SectionSpaceLaws → WeightedTranslationExpansion
def ThetaInterpolationOfOrderAndTaylorProperties : Prop := PowerSeriesOrderCriteria → EntireJetLaws →
    SectionSpaceLaws → ThetaProductJetInterpolation
def SectionDichotomyFromJetEstimates : Prop := PowerSeriesOrderCriteria → EntireJetLaws → FormalTranslationFactorization →
    FormalDerivativeIdealDichotomy → FilteredAlgebraMultiplicityBound → SectionZeroBound → SectionSpaceLaws →
  WeightedTranslationExpansion → ThetaProductJetInterpolation → SectionMultiplicityDichotomy

structure TorsionMultiplicityInputs : Prop where
  order : PowerSeriesOrderCriteria
  specialisationStabilizer : FormalDichotomyFromOrder
  count : MultiplicityCountFromOrder
  towerCombinationSystem : EntireJetLaws
  core6 : FormalTranslationFromJets
  theta : LatticeThetaExists
  zeros : SectionZeroBound
  additionLawsExistIff : ThetaProductPropertiesOfThetaBounds
  translation : TranslationFromSectionLaws
  coefficient_descent_from_points : ThetaInterpolationOfOrderAndTaylorProperties
  transfer_truncated_sum_bound : SectionDichotomyFromJetEstimates
  exists_generator_small_norm : TorsionSectionConstruction
  line : IntegralProjectionBound
  distinct : TorsionDistinctModuloLattice

theorem torsion_multiplicity_of_inputs (s : TorsionMultiplicityInputs) : VanishingOrderSubgroupBound := by
  intro p _ Λ A c T hp hΛ hc hA hT hInitial
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, hAtZero3, hper, hValEq⟩ := s.exists_generator_small_norm Λ η θ hθ p A c _ hp hc hA hInitial
  have additionLawsExistIff := s.additionLawsExistIff s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.transfer_truncated_sum_bound s.order s.towerCombinationSystem (s.core6 s.towerCombinationSystem)
      (s.specialisationStabilizer s.order) (s.count s.order) s.zeros additionLawsExistIff
    (s.translation additionLawsExistIff) (s.coefficient_descent_from_points s.order s.towerCombinationSystem
        additionLawsExistIff) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => torsionLift Λ (a.1 i)) f hf hAtZero3 hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.towerCombinationSystem _).2 f ((additionLawsExistIff Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (hValEq v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end ArithmeticResults.EllipticTorsionTheory
