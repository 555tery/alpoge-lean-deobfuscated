/- Reading edition
Combines local and global estimates for Witt null spaces with explicit bounds on level
exponents, weights and degrees to establish the lifted polynomial estimate.
-/

import P.NumberFields.W.WittScalingAndVanishingDescent
import P.Arithmetic.W.WittHomogenizationConstraintReduction
import P.Arithmetic.W.WeightFiltrationProductBounds
import P.Arithmetic.H.HomogenizationLawsProof

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 hSecondCoord levelWeight3 extendedWeight HeightNormalization scaledSubstitution levelExponent)

namespace WittNullSpaceDescentReduction

theorem null_mono_stage {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end WittNullSpaceDescentReduction

theorem lifted_estimate_of_local_global : WittNullSpaceDescentReduction := by
  intro localBounds hGlobal ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' hZBound hVanish
  have key : ∀ j ≤ s, ∀ F ∈ wittNullSpace p n k ρ u g τ γ j,
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (fun l => m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, hBoundJ⟩ := localBounds ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact hGlobal ι s n k hn τ p (levelExponent n k γ j) b hle m z' hZBound
        (hVanish _ (WittNullSpaceDescentReduction.null_mono_stage p _ n (hSecondCoord k) _ _ _ _ (by omega : j + 1 ≤ s) hBoundJ))
  exact key s le_rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open ArithmeticCore.E.PositivelyHomogeneous (stageCount ackermannBound2 hSecondCoord baseWeight3 levelWeight3 levelExponent degreeBudget2 smallSlack weightDenominator)

private theorem scale_const_cast (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold stageCount
  push_cast
  ring

private theorem ceil_scaled_le_degree_term {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(stageCount n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [scale_const_cast]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem level_exponent_le_three_mul_pow_five {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : levelExponent n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_scaled_le_degree_term (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold levelExponent
  linarith

private theorem base_weight_mul_level_exponent_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hGamma : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : baseWeight3 n k * (levelExponent n k γ i : ℝ) ≤ levelWeight3 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hFactorPos : (0 : ℝ) < (stageCount n k : ℝ) := by rw [scale_const_cast]; positivity
  have hr0 : (0 : ℝ) ≤ (stageCount n k : ℝ) * γ i := mul_nonneg hFactorPos.le hGamma
  have hD1 : (levelExponent n k γ i : ℝ) ≤ (stageCount n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold levelExponent
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hCoeffLeThreeKPowFive : (levelExponent n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast level_exponent_le_three_mul_pow_five hk hn hγ
  have hA : 1 / (stageCount n k : ℝ) * (levelExponent n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (stageCount n k : ℝ) * (levelExponent n k γ i : ℝ)
        ≤ 1 / (stageCount n k : ℝ) * ((stageCount n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [scale_const_cast]
          field_simp
  have hB : smallSlack k * (levelExponent n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ smallSlack k := by unfold smallSlack; positivity
    calc smallSlack k * (levelExponent n k γ i : ℝ) ≤ smallSlack k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hCoeffLeThreeKPowFive hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold smallSlack
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (stageCount n k : ℝ) + smallSlack k) * (levelExponent n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (weightDenominator k : ℝ) := by unfold weightDenominator; push_cast; positivity
  unfold baseWeight3 levelWeight3
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (weightDenominator k : ℝ) - (1 / (stageCount n k : ℝ) + smallSlack k) / (weightDenominator k : ℝ) *
      (levelExponent n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (stageCount n k : ℝ) + smallSlack k) * (levelExponent n k γ i : ℝ)) /
          (weightDenominator k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem lifting_parameter_bounds : LevelExponentAndDegreeBounds := by
  intro ι n s k τ γ g hn hnk hτ hGammaCondition
  have hk : 1 ≤ k := by omega
  have hKPos : 0 < k := by omega
  have e : degreeBudget2 n k = 12 * ((n + 1) * k ^ 5) := by unfold degreeBudget2 stageCount; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (stageCount n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold ackermannBound2
    apply Nat.ceil_le.2
    rw [scale_const_cast]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, hGamma, hγ⟩ := hGammaCondition i hi
    refine ⟨?_, ?_, base_weight_mul_level_exponent_le hk hnk hGamma hγ⟩
    · unfold levelExponent
      push_cast
      linarith [Nat.le_ceil ((stageCount n k : ℝ) * γ i)]
    · have hc := ceil_scaled_le_degree_term (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hKPos (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hKPos (by norm_num)
      rw [e]
      unfold levelExponent
      linarith
  · have hMulPowFiveLe : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have hPowSixLePowEight : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hKPos (by norm_num)
    have hKLePowEight : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hKPos (by norm_num)
    rw [e]
    unfold hSecondCoord
    linarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2 ConstantTuple2.CoverStage
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord variableWeights levelWeight3 extendedWeight HeightNormalization scaledSubstitution HomogenizationLaws SubstitutionLaws2 levelExponent degreeBudget2 pivotFrobeniusPow null_mono)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem mem_weight_at_most_of_linear_bound {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : CoordPolynomial K dep} (h₁ : P ∈ weightAtMost p dep K ω₁ a)
    (h₂ : P ∈ weightAtMost p dep K ω₂ b) :
    P ∈ weightAtMost p dep K ω (x * a + y * b) := mem_weightAtMost_iff.2 fun m hm => by
  have e : ∀ m : WittMultiIndex dep, indexWeight p (fun l => x * ω₁ l + y * ω₂ l) m =
      x * indexWeight p ω₁ m + y * indexWeight p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [indexWeight]
    | add a b ha hb => rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
    | single v c => simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (indexWeight_mono h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₂ m hm) hy

private theorem one_mem_weight_at_most6 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω x := by
  refine weightAtMost_mono5 hx ?_
  simpa using pow_mem_weight_le (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem level_exponent_add_cost_le_budget {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    levelExponent n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ degreeBudget2 n k := by
  have h1 : ⌈(stageCount n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [stageCount]
    push_cast
    ring)
  have hPowMono : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := hPowMono 4 (by norm_num)
  have h3 := hPowMono 3 (by norm_num)
  have h4 := hPowMono 1 (by norm_num)
  have e : degreeBudget2 n k = 12 * ((n + 1) * k ^ 5) := by rw [degreeBudget2, stageCount]; ring
  have hPowMulEq : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [levelExponent, e, hPowMulEq]
  omega

theorem assemble_local_lifting_bounds : NullSpaceTransferReduction := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn slotLabels _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hBudgetSpec, hGammaSize, hEvenPair⟩ := hN ι n s k τ γ g hn slotLabels hτ hγ
  have law := hH ι Unit n s k hn τ p (PrimeCoordinates.PrimeFieldClosure p)
  have phi := hΦ ι Unit n s k hn τ p (PrimeCoordinates.PrimeFieldClosure p)
  have rel := hR ι κ n s k hn slotLabels τ u p ρ E hτ hρ
  have hPSpec := hP ι κ n s k hn slotLabels τ u g p ρ E hτ
  have hBSpec := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have hBudgetReal : 4 * (degreeBudget2 n k : ℝ) + 2 * k ≤ hSecondCoord k := by exact_mod_cast hEvenPair
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hBudgetNonneg : (0 : ℝ) ≤ degreeBudget2 n k := Nat.cast_nonneg _
  generalize scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ = Φ at phi rel hPSpec ⊢
  have mul : ∀ {a b : ℕ} {F G : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι Unit s => n},
      F ∈ weightAtMost p _ _ (extendedWeight n k τ) a →
      G ∈ weightAtMost p _ _ (extendedWeight n k τ) b → HeightNormalization p _ n k hn τ (a + b) (F * G) =
          HeightNormalization p _ n k hn τ a F * HeightNormalization p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [HeightNormalization, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF)
        (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι Unit s => n},
      F ∈ weightAtMost p _ _ 1 d →
      HeightNormalization p _ n k hn τ a F ∈ weightAtMost p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k,
      Φ A ∈ weightAtMost p _ _ (extendedWeight n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ weightAtMost p _ _ 1 (n * k) :=
          fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (mem_weight_at_most_of_linear_bound (x := ((n + 1) * k ^ 2 : ℕ))
        (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2
                     (hBudgetSpec l).2) hA hA)
    refine ⟨weightAtMost_mono5 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P hPMem
  obtain ⟨d1, d2, d3⟩ := hGammaSize i hi
  have hLevelLe : (n : ℝ) * k + levelExponent n k γ i ≤ degreeBudget2 n k := by exact_mod_cast d2
  have wt : Φ P ∈ weightAtMost p _ _ (extendedWeight n k τ) (levelExponent n k γ i) := by
    refine weightAtMost_mono5 ?_ ((phi P).2.2.1 _ _ hPMem.1.1
        (mem_weight_at_most_of_linear_bound (Nat.cast_nonneg (stageCount n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hBudgetSpec l).1) hPMem.1.2 hPMem.1.1)).1
    linarith
  have hDegBound := weightAtMost_mono5 hLevelLe (dg (levelExponent n k γ i) (cof P hPMem.1.1).2)
  refine ⟨wt, ?_⟩
  rw [null_succ]
  refine Submodule.mem_sup_right ⟨⟨weightAtMost_mono5 (by linarith) hDegBound, ?_⟩,
      (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : HeightNormalization p _ n k hn τ (levelExponent n k γ i) (Φ P) ∈ weightAtMost p _ _ (extendedWeight n k τ) (levelExponent n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * levelExponent n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ ArithmeticCore.E.PositivelyHomogeneous.baseWeight3 n k := by unfold ArithmeticCore.E.PositivelyHomogeneous.baseWeight3 ArithmeticCore.E.PositivelyHomogeneous.smallSlack; positivity
    refine weightAtMost_mono5 (by linarith) (mem_weight_at_most_of_linear_bound (y := ∑ l, |extendedVariableWeights (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |extendedVariableWeights (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [extendedVariableWeights, variableWeights, extendedWeight, ArithmeticCore.E.PositivelyHomogeneous.slotIndicatorWeight]; ring)
    · exact le_of_eq (by simp only [extendedVariableWeights, variableWeights, extendedWeight, ArithmeticCore.E.PositivelyHomogeneous.slotIndicatorWeight]; ring)
    · simpa only [extendedWeight, ArithmeticCore.E.PositivelyHomogeneous.slotIndicatorWeight, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {selectedFrobeniusPower p n (unitSlotIndex (ι := ι) s) g i f} ⊔
    relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) ⊔ null p
        (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k)
      (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) (extendedVariableWeights n k τ u) (levelWeight3 k γ) (selectedFrobeniusPower p n (unitSlotIndex s) g) i :=
          ⟨_, rfl⟩
  have s1 : Submodule.span _ {selectedFrobeniusPower p n (unitSlotIndex (ι := ι) s) g i f} ⊔
    relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) (extendedVariableWeights n k τ u)
      (levelWeight3 k γ)
    (selectedFrobeniusPower p n (unitSlotIndex s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, hZSpec⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ HeightNormalization p _ n k hn τ (degreeBudget2 n k) (Φ X) ∈ S * weightAtMost p _ _ 1 (2 * (degreeBudget2 n k : ℝ)) :=
    ⟨(S * weightAtMost p _ _ 1 (2 * (degreeBudget2 n k : ℝ))).comap (({
      toFun := HeightNormalization p _ n k hn τ (degreeBudget2 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeCoordinates.PrimeFieldClosure p] _) ∘ₗ Φ.toLinearMap),
          fun _ => Iff.rfl⟩
  have hGLeK : g i ≤ k := (hγ i hi).1
  have hNullBound : ∀ j ≤ i, null p _ n k (wittRelationFamily4 p n ρ) τ γ (selectedFrobeniusPower p n u g) j * weightAtMost p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j hPrevLe =>
      rw [null_succ, Submodule.sup_mul]
      refine sup_le (hPrevLe (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (hZSpec _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have hLevelStep := level_exponent_add_cost_le_budget (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, degreeBudget2 n k = levelExponent n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * degreeBudget2 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * degreeBudget2 n k by omega)
      have e := mul w (weightAtMost_mono5 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (null_mono p _ n _ _ _ _ _ hj hw))
          (weightAtMost_mono5 hb' (dg b (cof A hA).2))
  have hPMemZ : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hPMem.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (hNullBound i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZSpec _).2 (mul_le_mul' s1 le_rfl (hPSpec i hi hGLeK A hA).2))
    · exact (hZSpec _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, degreeBudget2 n k = levelExponent n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ degreeBudget2 n k := Nat.cast_le.2 (by omega)
  have hGCastLe : (g i : ℝ) ≤ k := Nat.cast_le.2 hGLeK
  have e := mul wt (one_mem_weight_at_most6 (Nat.cast_nonneg a))
  have e1 : HeightNormalization (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ a 1 =
      pivotFrobeniusPow p _ n hn ^ a := by
    rw [pivotFrobeniusPow, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [hZSpec, e] at hPMemZ
  obtain ⟨α, β, γ', hα, hβ, hγ', hDecomp⟩ := (hBSpec ⟨i, hi⟩).2 a (g i)
  have hEvalPow : selectedFrobeniusPower p n (unitSlotIndex (ι := ι) s) g i f = wittFrobeniusSubstitution p _ _ (X (hQBound8 ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [selectedFrobeniusPower, unitSlotIndex, ArithmeticCore.E.PositivelyHomogeneous.stageChoice2, hi, dite_true]
  rw [← hEvalPow] at hDecomp
  have hb := (hBSpec ⟨i, hi⟩).1
  generalize HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (levelExponent n k γ i) (Φ P) = T at hPMemZ hDegBound ⊢
  rw [← mul_one T, hDecomp, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul hPMemZ hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (weightAtMost_mul_le3.trans (weightAtMost_mono5 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost hDegBound hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
        (weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost hDegBound hγ'))

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex hQBound8 pairGradingTwist hSecondCoord relationWittFamily relationPolys pivotFrobeniusPow slot_bezout_identity indexWeight_single_eq_one)

private theorem coeff_zero_pow_mem_relation_space3 {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m k' : ℕ)
    (hk : 1 ≤ k') (r : CoordinateFamily p σ (CoordPolynomial K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ relationSpace p K (m + 1) k' r := by
  let v : CoordIndex (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hMem := indexWeight_single_eq_one (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hMem.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hMem]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

private theorem auxiliary_relation_witt_eq {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ) (j : Fin s) :
    wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      relationWittFamily (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (selectedVariableFamily u)
          (Sum.inr ((j, ()), 1)) := by
  simp [wittRelationFamily4, extendedRelationPolys, relationWittFamily, relationPolys]

theorem auxiliary_relation_power_decomposition : BoundedSlotBezoutIdentity := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have hOneLe : 1 ≤ hSecondCoord k := by
      have hOneLePow := Nat.one_le_pow 8 k hk
      unfold hSecondCoord
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeff_zero_pow_mem_relation_space3 p (PrimeCoordinates.PrimeFieldClosure p) m (hSecondCoord k) hOneLe
          (wittRelationFamily4 p (m + 1) (extendedRelationPolys (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [auxiliary_relation_witt_eq]
    exact slot_bezout_identity ι Empty Unit n s k hn τ Empty.elim (selectedVariableFamily u) p j () a G

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end
