/- Reading edition
Proves the weighted sum identity over places lying above, finiteness of relevant supports,
the nonarchimedean determinant bound, and the logarithmic product formula, then derives
the global minor sum bound.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent
import P.Arithmetic.P.PowerSeriesRootFactorizationBounds

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField Module ArithmeticCore.One ArithmeticCore.NumberFields
open StatementData (ht logarithmicRadical2)

def NestedPowerBound {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B)
    (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def conjugateResidueMinor {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (residueRatio x₀ (v b))).det

open Classical in
def placeCostExponent {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log
        (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def ResidueRatioCostBound (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F)
    (transferCost : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), RestrictsToPositivePower P w →
    (∀ t : k, ∃ γ, IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (t • u) γ) → w c ≤
        Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
      w (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) ≤ 1) →
    P (residueRatio x₀ u) ≤ Real.exp (transferCost P) * min (P x₀) (P (1 - x₀))

def AdaptedTangentData (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ∧
      ∀ b, V b l / x l = directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) (v b) f

def FinitePlaceRestrictionExists : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, NestedPowerBound ι W w) ∧ (∀ W w w', NestedPowerBound ι W w → NestedPowerBound ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def PlaceNormFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def ResidueCharacteristicFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ,
    q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def LogProductFormula3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def WeightedSumOverPlacesAbove : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W =
      finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def LocalResidueRatioEstimate : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ),
      finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → RestrictsToPositivePower P w → order w π = 1 →
      (∀ t : k, ∃ γ, IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
    w (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) ≤ 1) →
  P (residueRatio x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (residueRatio x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (residueRatio x₀ u) * P (algebraMap k F π) < 1)

def IsUniformizerOrderFamily (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), RestrictsToPositivePower P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P

def SmallPrimeCostBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), IsUniformizerOrderFamily k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), placeCostExponent d x₀ e P ≤
        finrank ℚ F * (10 * (d + 1) ^ 3)

def CoprimeCostBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 →
      IsUniformizerOrderFamily k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), placeCostExponent d x₀ e P ≤
        finrank ℚ F * (logarithmicRadical2 x₀ + logRootDiscriminant F)

def CostSupportFinite : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → IsUniformizerOrderFamily k e →
    (Function.support (placeCostExponent d x₀ e)).Finite

def ResidueRatioBoundAssembly : Prop := FinitePlaceRestrictionExists → PlaceNormFacts → ResidueCharacteristicFacts → LocalResidueRatioEstimate → SmallPrimeCostBound → CoprimeCostBound →
    CostSupportFinite →
  finitePlaceResidueRatioBound

def NonarchimedeanDetBound : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ)
    (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def FiniteMinorEstimate : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (transferCost : FinitePlace F → ℝ) (W : FinitePlace L)
  (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k),
      AdaptedTangentData k d s e x₀ v x V →
  ResidueRatioCostBound k d x₀ transferCost → NestedPowerBound (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, HasPadicCorrection w x ((C * V) a)) →
    W (conjugateResidueMinor x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (transferCost (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def ArchimedeanMinorEstimate : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
  (C : Matrix (Fin s) (Fin s) k),
  AdaptedTangentData k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (conjugateResidueMinor x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def TangentHeightFromLocalBounds : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), NestedPowerBound (algebraMap k L) W w →
        (∀ a, HasPadicCorrection w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → HasHeightGap x V G

def GlobalMinorSumBound : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L)
      (transferCost : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F)
  (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, transferCost P = 0) → ∑ P ∈ S, transferCost P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (transferCost (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def InvariantSizeConstantBound : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤
      factorialBound d

def TangentHeightReductionFromPlaceBounds2 : Prop := ResidueRatioEmbeddingMinor2 → PlaceRestrictionFormulas → finitePlaceResidueRatioBound → FiniteMinorEstimate → ArchimedeanMinorEstimate →
    TangentHeightFromLocalBounds →
  GlobalMinorSumBound → InvariantSizeConstantBound → LogDerivTangentHeightBound2

def LocalResidueEstimateReduction : Prop := ResidueRatioPlaceBound2 → PlaceNormFacts → LocalResidueRatioEstimate
def CoprimeCostFromDiscriminant : Prop := RamificationDiscriminantBound → CoprimeCostBound
def RamificationCostBound : Prop := RamificationDiscriminantBound → CostSupportFinite
def NonarchimedeanMinorBound : Prop := NonarchimedeanDetBound → FinitePlaceRestrictionExists → FiniteMinorEstimate
def ArchimedeanMinorBound : Prop := ResidueRatioPlaceBound2 → ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound.ComplexDetColumnBound → ArchimedeanMinorEstimate
def TangentBoundBaseChange : Prop := PlaceRestrictionFormulas → LogProductFormula3 → WeightedSumOverPlacesAbove → TangentHeightFromLocalBounds
def GlobalSumFromComplementaryHeight : Prop := PlaceRestrictionFormulas → WeightedSumOverPlacesAbove → ComplementaryHeightBound → GlobalMinorSumBound

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module

theorem weighted_sum_over_places_above : WeightedSumOverPlacesAbove := by
  classical
  intro F L _ _ _ _ below m f hNormConst3 hf
  choose t ht hsum using hNormConst3
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have hfNe : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 hfNe) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v hWitness => hf.mem_toFinset.2 hWitness),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module
open StatementData (ht)

namespace GlobalSumFromComplementaryHeight

theorem log_min_support_finite {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0)
    (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem weighted_pullback_support_finite {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (hNormConst3 : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v)
    (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := hNormConst3 v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end GlobalSumFromComplementaryHeight

open GlobalSumFromComplementaryHeight in
theorem global_minor_sum_bound : GlobalSumFromComplementaryHeight := by
  intro hSetup hCS hTransferInput k F L _ _ _ _ _ _ _ _ s x₀ ψ transferCost S B below m h0 h1 hS hB _ hNormConst3
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => transferCost P + Real.log (min (P x₀) (P (1 - x₀))) with hgDef2
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with hHDef2
  have hCostSupportFinite : (Function.support transferCost).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have hGSupportFinite : (Function.support g).Finite :=
    (hCostSupportFinite.union (log_min_support_finite h0 h1)).subset (Function.support_add _ _)
  have hCostFinsumEq : ∑ᶠ P, transferCost P = ∑ P ∈ S, transferCost P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have hGFinsumLe : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [hgDef2, finsum_add_distrib hCostSupportFinite (log_min_support_finite h0 h1), hCostFinsumEq]
    linarith
  have hcusp := hTransferInput F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (hNormConst3 a) hGSupportFinite
    have hinf := (hSetup F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => weighted_pullback_support_finite (below a) (m a) g
      (fun v => (hNormConst3 a v).imp fun t ht => ht.1) hGSupportFinite
  have hInfinitePlaceSumEq : ∑ W : InfinitePlace L, W.mult * ∑ a,
      Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hHDef2, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (transferCost (below a W) + Real.log
      (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L,
            W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, hInfinitePlaceSumEq, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) :=
          Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end ArithmeticCore.UniformExplicitBoundsForm

end

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem nonarchimedean_det_bound : NonarchimedeanDetBound := by
  intro L _ v s N b hWitness hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := hWitness.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i)
        Finset.univ_nonempty
  refine hσ.trans ?_
  have hSignVal : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, hSignVal, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end ArithmeticCore.UniformExplicitBoundsForm

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField

namespace LogProductFormula3

theorem log_finprod_eq_finsum_log2 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end LogProductFormula3

theorem log_product_formula6 : LogProductFormula3 := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have hLog := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), LogProductFormula3.log_finprod_eq_finsum_log2 hM] at hLog
  simpa [Real.log_pow] using hLog

end ArithmeticCore.UniformExplicitBoundsForm

end
