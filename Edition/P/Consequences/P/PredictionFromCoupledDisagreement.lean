/- Reading edition
Constructs a predictor from the conditioning variable whose error probability is at most
the disagreement probability of two conditionally coupled copies.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.CouplingPrediction
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem exists_predictor_error_le_disagreement [Nonempty α] (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.hProb2 (fun ω => X ω ≠ m (W ω)) ≤ (μ.copyFiltration W).hProb2 (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨hasCubeInputSize, hPBound2⟩ : ∃ hasCubeInputSize : γ → ℝ, ∀ b, hasCubeInputSize b = μ.hProb2 fun ω =>
      W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨joint2, hJointDef2⟩ : ∃ joint2 : α → γ → ℝ, ∀ a b, joint2 a b = μ.hProb2 fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → joint2 (X ω) b ≤ joint2 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => joint2 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have hJointLe : ∀ a b, joint2 a b ≤ hasCubeInputSize b := fun a b => by
    rw [hJointDef2, hPBound2]; unfold FiniteDistribution.hProb2
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have hJointNonneg : ∀ a b, 0 ≤ joint2 a b := fun a b => by
    rw [hJointDef2]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = hasCubeInputSize b - joint2 a b := by
    intro a b
    rw [hPBound2, hJointDef2, FiniteDistribution.hProb2, FiniteDistribution.hProb2, Finset.sum_filter,
        Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have hSqSum : (μ.copyFiltration W).hProb2 (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / hasCubeInputSize (W ω) * (hasCubeInputSize (W ω) - joint2 (X ω) (W ω)) := by
    unfold FiniteDistribution.hProb2 FiniteDistribution.copyFiltration
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [hPBound2]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [hSqSum]
  calc μ.hProb2 (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (hasCubeInputSize b - joint2 (m b) b) := by
        rw [FiniteDistribution.hProb2, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / hasCubeInputSize b * (hasCubeInputSize b - joint2 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have hsb : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = hasCubeInputSize b := by rw [hPBound2, FiniteDistribution.hProb2]
        rw [hsb]
        rcases (hJointNonneg (m b) b).trans (hJointLe (m b) b) |>.eq_or_lt with h0 | h0
        · have := hJointLe (m b) b
          rw [← h0] at this ⊢
          have h' : joint2 (m b) b = 0 := le_antisymm this (hJointNonneg _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / hasCubeInputSize (W ω) * (hasCubeInputSize (W ω) - joint2 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((hJointNonneg (X ω) (W ω)).trans (hJointLe _ _)))
        linarith [hm (W ω) ω hω rfl]

end ArithmeticResults.SumProduct2.CouplingPrediction
