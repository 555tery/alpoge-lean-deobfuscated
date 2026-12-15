/- Reading edition
Establishes a scale-dependent entropy estimate for integer thresholds when the observation
determines the label and noisy sum and the independent noise has small tails.
-/

module
public import P.Consequences.T.ThresholdEntropyViaCrossingLoss
public import P.Consequences.T.ThresholdEntropyAndCopySeparation
public import P.Consequences.B.BoundedMultiplicityProbabilitySum
public import P.Consequences.I.IntegerWindowOverlapCount

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.NoisyThresholdEntropy
open Finset Real IntegerTailDefinitions
open scoped Classical

private lemma prob_mono2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma prob_nonneg2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem exists_noisy_threshold_entropy_bound (additionLawsExistIff : EntropyBasics) (ε : ℝ) (hε : 0 < ε) (hLeOne : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : FiniteDistribution Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.hProb2 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.hProb2 (fun ω => A (c ω) (Z ω)) * μ.hProb2 (fun ω => B (V ω))) →
    μ.IsDeterminedBy W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.hProb2 (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.hProb2 (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) *
        tailWeight (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) +
        μ.hProb2 (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, hFourAux4, hW⟩ := UpperLevelWeights.exists_upper_level_weights ε hε hLeOne
  refine ⟨θ, hθ, hFourAux4, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hTheta r R hR hrR hneg hProbBound η hη
  have hw' := hμ.1
  have hrLeR : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have hHalfLt : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := ThresholdSeparation.add_half_lt_int_iff (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.hProb2 (fun ω => (R : ℤ) < V ω) with hwInv
  have hw0 : 0 ≤ w := prob_nonneg2 μ hμ _
  have hwLeTheta : w ≤ θ := (ThresholdSeparation.prob_mono_on_supp μ hw' fun ω _ h => by omega).trans hProbBound
  have hM : ∀ l, 0 ≤ μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l) ∧
      μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (prob_nonneg2 μ hμ _) (prob_nonneg2 μ hμ _), div_le_one_of_le₀ ?_ (prob_nonneg2 μ hμ _)⟩
    exact prob_mono2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (tailWeight (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hwLeTheta hη
  choose t q hPos12 htLower hqPos2 hqLower hbound using hex
  have step : ∀ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => ThresholdCrossingLoss.threshold_condEntropy_le_crossing_loss additionLawsExistIff μ Z V c W hμ hTheta _ t q hPos12 htLower hqPos2 hqLower
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have hMuEq2 : ∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) = 1 := by
    have := BinaryEntropyBounds.sum_prob_event_fibers μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold FiniteDistribution.hProb2
    simpa using hμ.2
  have hSumBound : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.hProb2 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.hProb2 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.hProb2 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.hProb2 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.hProb2 (fun ω => c ω = l) * (3 * ε / 256 * (tailWeight
        (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.hProb2 (fun ω => c ω = l) with hm
    set A := μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with hADef2
    set P := A / m with hPDef4
    have hm0 : 0 ≤ m := prob_nonneg2 μ hμ _
    have hANonneg : 0 ≤ A := prob_nonneg2 μ hμ _
    have hBetaPos2 : A ≤ m := prob_mono2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ hBetaPos2) hANonneg
      · rw [hPDef4]; field_simp
    have hNegLogT : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (hPos12 l).le (htLower l).le]
    have hNegLogOneSubT : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [htLower l] : 0 ≤ 1 - t l) (by linarith [hPos12 l])]
    have hNegLogQ : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (hqPos2 l).le (hqLower l).le]
    have hNegLogOneSubQ : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [hqLower l] : 0 ≤ 1 - q l) (by linarith [hqPos2 l])]
    have Sc : ∑ j ∈ range R, (μ.hProb2 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.hProb2 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => prob_mono2 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (hHalfLt _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLowerTail : (μ.hProb2 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg hANonneg
    have hUpperTail : (μ.hProb2 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left hProbBound hANonneg
    have hProbEq : (μ.hProb2 fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have hOverlap := EventMultiplicity.sum_prob_le_of_bounded_overlap μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IntegerWindowCounting.card_filter_crossing_le R r (2 * R) (Z ω)))
    have hOverlapShift := EventMultiplicity.sum_prob_le_of_bounded_overlap μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IntegerWindowCounting.card_filter_crossing_le R r (2 * R) (Z ω + r)))
    have hSumLt : ∑ j ∈ range R, (μ.hProb2 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.hProb2 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.hProb2 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.hProb2 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => ThresholdSeparation.prob_le_add_of_imp_or_on_supp μ hw' fun ω _ h => by
          have h1 := (hHalfLt _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((hHalfLt _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hANonneg
      have h6 := mul_le_mul_of_nonneg_left hLowerTail (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have hSumNotLt : ∑ j ∈ range R, (μ.hProb2 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.hProb2 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.hProb2 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.hProb2 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.hProb2 (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (ThresholdSeparation.prob_le_add_of_imp_or_on_supp μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (ThresholdSeparation.prob_le_add_of_imp_or_on_supp μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((hHalfLt _ _).mpr h')
        have h2 := (hHalfLt _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hProbEq]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hANonneg
      have h6 := mul_le_mul_of_nonneg_left hUpperTail (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← hADef2, ← hm, ← hPDef4] at hb
    have f1 := mul_le_mul_of_nonneg_right hSumLt hNegLogT
    have hMulLeSc := mul_le_mul_of_nonneg_right Sc hNegLogQ
    have hMulLeShift := mul_le_mul_of_nonneg_right hSumNotLt hNegLogOneSubQ
    rw [hA] at f1 hMulLeSc hMulLeShift
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (tailWeight P + w) + η)) =
        R * m * (3 * ε / 256 * (tailWeight P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.hProb2 (fun ω => c ω = l) * (3 * ε / 256 * (tailWeight
        (μ.hProb2 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum hSumBound
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hMuEq2, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end ArithmeticResults.SumProduct2.NoisyThresholdEntropy
