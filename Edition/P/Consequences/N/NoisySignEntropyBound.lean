/- Reading edition
Bounds the conditional entropy of positivity for an integer variable when observations
determine its label and noisy sum and independent noise is rarely nonzero.
-/

module
public import P.Consequences.B.BinaryConditionalLogLoss

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.NoisySignEntropy
open Finset Real IntegerTailDefinitions
open scoped Classical

private lemma prob_mono2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma prob_nonneg2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem exists_noisy_sign_entropy_bound (additionLawsExistIff : EntropyBasics) (ε : ℝ) (hε : 0 < ε) (hLeOne : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : FiniteDistribution Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.hProb2 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.hProb2 (fun ω => A (c ω) (Z ω)) * μ.hProb2 (fun ω => B (V ω))) →
    μ.IsDeterminedBy W (fun ω => (c ω, Z ω + V ω)) →
    μ.hProb2 (fun ω => V ω < 0) ≤ θ → μ.hProb2 (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) *
        tailWeight (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) +
        μ.hProb2 (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, hFourAux4, hW⟩ := UpperLevelWeights.exists_upper_level_weights ε hε hLeOne
  refine ⟨θ, hθ, hFourAux4, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hDetAux4 hneg hpos η hη
  set w := μ.hProb2 (fun ω => 0 < V ω) with hwInv
  have hw0 : 0 ≤ w := prob_nonneg2 μ hμ _
  have hM : ∀ l, 0 ≤ μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l) ∧
      μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (prob_nonneg2 μ hμ _) (prob_nonneg2 μ hμ _), div_le_one_of_le₀ ?_ (prob_nonneg2 μ hμ _)⟩
    exact prob_mono2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (tailWeight (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q hPos12 htLower hqPos2 hqLower hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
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
  have hHalf2 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have hMuEq2 : ∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) = 1 := by
    have := BinaryEntropyBounds.sum_prob_event_fibers μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold FiniteDistribution.hProb2
    simpa using hμ.2
  have remaining_condition : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.hProb2 fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.hProb2 (fun ω => c ω = l) * (3 * ε / 256 * (tailWeight
        (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.hProb2 (fun ω => c ω = l) with hm
    set A := μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) with hADef2
    set P := A / m with hPDef4
    have hm0 : 0 ≤ m := prob_nonneg2 μ hμ _
    have hBetaPos2 : A ≤ m := prob_mono2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ hBetaPos2) (prob_nonneg2 μ hμ _)
      · rw [hPDef4]; field_simp
    have hQTrue : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [hQTrue, hQF]
    have e1 : (μ.hProb2 fun ω => x ω ∧ Y ω = (True, l)) ≤ A := prob_mono2 μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (hHalf2 _).mp h.1⟩
    have e2 : (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [hwInv, ← this]
      refine prob_mono2 μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (hHalf2 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((hHalf2 _).mpr h')
      omega
    have e3 : (μ.hProb2 fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.hProb2 (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := prob_mono2 μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (hHalf2 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((hHalf2 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.hProb2 (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (prob_nonneg2 μ hμ _)
    have hEstimate12 : (μ.hProb2 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := prob_mono2 μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have hNlFalse := hnl (False, l)
    rw [hQTrue] at n1
    rw [hQF] at hNlFalse
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have hScaledFirst := mul_le_mul_of_nonneg_right e3 hNlFalse.1
    have hConstraint := mul_le_mul_of_nonneg_right hEstimate12 hNlFalse.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← hADef2, ← hm, ← hPDef4] at hb
    have hP0 : 0 ≤ P := div_nonneg (prob_nonneg2 μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := hNlFalse.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 hScaledFirst
    nlinarith
  calc μ.condEntropy x W ≤ _ := hCondEntLe.trans hEntropyBound
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) * (3 * ε / 256 * (tailWeight
        (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum remaining_condition
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hMuEq2, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end ArithmeticResults.SumProduct2.NoisySignEntropy
