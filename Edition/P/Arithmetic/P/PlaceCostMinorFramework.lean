/- Reading edition
Defines conjugate minors of residue ratios, local place cost exponents and tangent
hypotheses, then states the local, archimedean and global estimates that are combined into
a tangent height lower bound.
-/

import P.Arithmetic.T.TangentHeightReductionFramework
import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField Module ArithmeticCore.One ArithmeticCore.NumberFields
open StatementData (ht logarithmicRadical2)

def NestedPowerBound {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def conjugateResidueMinor {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (residueRatio x₀ (v b))).det

open Classical in
def placeCostExponent {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def ResidueRatioCostBound (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (transferCost : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), IsCompatibleOver P w →
    (∀ t : k, ∃ γ, IsRootInvariantTangentLift (lmulCharpolyCoeffs k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
      w (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) ≤ 1) →
    P (residueRatio x₀ u) ≤ Real.exp (transferCost P) * min (P x₀) (P (1 - x₀))

def AdaptedTangentData (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, IsRootInvariantTangentLift (lmulCharpolyCoeffs k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ∧
      ∀ b, V b l / x l = directionalLogDeriv (lmulCharpolyCoeffs k d x₀) (v b) f

def FinitePlaceRestrictionExists : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, NestedPowerBound ι W w) ∧ (∀ W w w', NestedPowerBound ι W w → NestedPowerBound ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def PlaceNormFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def ResidueCharacteristicFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def LogProductFormula3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def WeightedSumOverPlacesAbove : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def LocalResidueRatioEstimate : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → IsCompatibleOver P w → order w π = 1 → (∀ t : k, ∃ γ, IsRootInvariantTangentLift
      (lmulCharpolyCoeffs k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
    w (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) ≤ 1) →
  P (residueRatio x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (residueRatio x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (residueRatio x₀ u) * P (algebraMap k F π) < 1)

def IsUniformizerOrderFamily (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), IsCompatibleOver P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def SmallPrimeCostBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), IsUniformizerOrderFamily k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), placeCostExponent d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def CoprimeCostBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → IsUniformizerOrderFamily k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), placeCostExponent d x₀ e P ≤ finrank ℚ F *
        (logarithmicRadical2 x₀ + logRootDiscriminant F)

def CostSupportFinite : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → IsUniformizerOrderFamily k e →
    (Function.support (placeCostExponent d x₀ e)).Finite

def ResidueRatioBoundAssembly : Prop := FinitePlaceRestrictionExists → PlaceNormFacts → ResidueCharacteristicFacts →
    LocalResidueRatioEstimate → SmallPrimeCostBound → CoprimeCostBound → CostSupportFinite →
  finitePlaceResidueRatioBound

def NonarchimedeanDetBound : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def FiniteMinorEstimate : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (transferCost : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), AdaptedTangentData k d s e x₀ v x V →
  ResidueRatioCostBound k d x₀ transferCost → NestedPowerBound (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, HasPadicCorrection w x ((C * V) a)) →
    W (conjugateResidueMinor x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (transferCost (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def ArchimedeanMinorEstimate : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  AdaptedTangentData k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (conjugateResidueMinor x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def TangentHeightFromLocalBounds : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), NestedPowerBound (algebraMap k L) W w → (∀ a, HasPadicCorrection w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → HasHeightGap x V G

def GlobalMinorSumBound : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (transferCost : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, transferCost P = 0) → ∑ P ∈ S, transferCost P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (transferCost (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def InvariantSizeConstantBound : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ factorialBound d

def TangentHeightReductionFromPlaceBounds : Prop := ResidueRatioEmbeddingMinor → PlaceRestrictionFormulas →
    finitePlaceResidueRatioBound → FiniteMinorEstimate → ArchimedeanMinorEstimate → TangentHeightFromLocalBounds →
  GlobalMinorSumBound → InvariantSizeConstantBound → LogDerivTangentHeightBound

def LocalResidueEstimateReduction : Prop := ResidueRatioPlaceBound → PlaceNormFacts → LocalResidueRatioEstimate
def CoprimeCostFromDiscriminant : Prop := RamificationDiscriminantBound → CoprimeCostBound
def RamificationCostBound : Prop := RamificationDiscriminantBound → CostSupportFinite
def NonarchimedeanMinorBound : Prop := NonarchimedeanDetBound → FinitePlaceRestrictionExists → FiniteMinorEstimate
def ArchimedeanMinorBound : Prop := ResidueRatioPlaceBound →
    ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound.ComplexDetColumnBound → ArchimedeanMinorEstimate
def TangentBoundBaseChange : Prop := PlaceRestrictionFormulas → LogProductFormula3 → WeightedSumOverPlacesAbove →
    TangentHeightFromLocalBounds
def GlobalSumFromComplementaryHeight : Prop := PlaceRestrictionFormulas → WeightedSumOverPlacesAbove →
    ComplementaryHeightBound → GlobalMinorSumBound

end ArithmeticCore.UniformExplicitBoundsForm
