/- Reading edition
Bounds conditional threshold entropy by label-dependent logarithmic losses for threshold
crossings when the conditioning variable determines the label and the perturbed sum.
-/

module
public import P.Consequences.B.BinaryConditionalLogLoss

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ThresholdCrossingLoss
open Finset Real
open scoped Classical

private lemma prob_mono2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma prob_nonneg2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem threshold_condEntropy_le_crossing_loss (additionLawsExistIff : EntropyBasics) {Ω δ γ : Type} (μ : FiniteDistribution Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.IsProbability) (hDetAux4 : μ.IsDeterminedBy W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (hPos12 : ∀ l, 0 < t l) (htLower : ∀ l, t l < 1) (hqPos2 : ∀ l, 0 < q l) (hqLower : ∀ l, q l < 1) :
    μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.hProb2 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.hProb2 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.hProb2 fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.hProb2 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, hPos12, htLower, hqPos2, hqLower]
  have hdet' : μ.IsDeterminedBy W Y := by
    intro ω hω ω' hOmegaMem h
    have := hDetAux4 ω hω ω' hOmegaMem h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have hCondEntLe : μ.condEntropy x W ≤ μ.condEntropy x Y := (additionLawsExistIff μ x Y W hμ).2.2.2.1 hdet'
  have hEntropyBound := BinaryLogLoss.condEntropy_le_sum_binary_log_loss μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.hProb2 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.hProb2 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (prob_nonneg2 μ hμ _) (hnl y).1) (mul_nonneg (prob_nonneg2 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.condEntropy x W ≤ _ := hCondEntLe.trans hEntropyBound
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have hQTrue : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [hQTrue, hQF]
      have n1 := hnl (True, l)
      have hNlFalse := hnl (False, l)
      rw [hQTrue] at n1
      rw [hQF] at hNlFalse
      have e1 : (μ.hProb2 fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.hProb2 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        prob_mono2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.hProb2 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        prob_mono2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have hProbFalseLe : (μ.hProb2 fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.hProb2 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        prob_mono2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have hProbNotLe : (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.hProb2 fun ω => c ω = l :=
        prob_mono2 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have hScaledFirst := mul_le_mul_of_nonneg_right hProbFalseLe hNlFalse.1
      have hScaledSecond := mul_le_mul_of_nonneg_right hProbNotLe hNlFalse.2
      linarith

end ArithmeticResults.SumProduct2.ThresholdCrossingLoss
