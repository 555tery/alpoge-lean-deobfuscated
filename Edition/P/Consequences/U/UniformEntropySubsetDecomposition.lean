/- Reading edition
Decomposes joint and conditional entropy under a uniform distribution into weighted
contributions from a subset and its complement using the membership indicator.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions
public import P.Consequences.E.EntropyLawsAndCouplingMarginals

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.UniformSubsetEntropy
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem uniform_prob_inter_subset (s t : Finset Ω) (htSpec : t ⊆ s) (Z : Ω → α) (z : α) :
    (FiniteDistribution.uniform2 s).hProb2 (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (FiniteDistribution.uniform2 t).hProb2 fun ω => Z ω = z := by
  rw [DistributionIdentities.uniform_prob_eq_card_filter_div_card, DistributionIdentities.uniform_prob_eq_card_filter_div_card]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨htSpec h.1, h.2, h.1⟩⟩

theorem sum_uniform_prob_eq_one (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (FiniteDistribution.uniform2 t).hProb2 (fun ω => Z ω = z) = 1 := by
  simp only [DistributionIdentities.uniform_prob_eq_card_filter_div_card, ← sum_div]
  have hZMemS : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise hZMemS).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem uniform_entropy_pair_membership (s t : Finset Ω) (htSpec : t ⊆ s) (Z : Ω → α) :
    (FiniteDistribution.uniform2 s).partitionEntropy (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (FiniteDistribution.uniform2 t).partitionEntropy Z + (#(s \ t) / #s : ℝ) * (FiniteDistribution.uniform2 (s \ t)).partitionEntropy Z +
        (FiniteDistribution.uniform2 s).partitionEntropy (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [DistributionIdentities.entropy_eq_sum_of_image_subset _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    DistributionIdentities.entropy_eq_sum_of_image_subset (FiniteDistribution.uniform2 s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((FiniteDistribution.uniform2 s).hProb2 fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (FiniteDistribution.uniform2 t).hProb2 fun ω => Z ω = z := by
    intro z
    rw [← uniform_prob_inter_subset s t htSpec Z z]
    unfold FiniteDistribution.hProb2
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((FiniteDistribution.uniform2 s).hProb2 fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (FiniteDistribution.uniform2 (s \ t)).hProb2 fun ω => Z ω = z := by
    intro z
    rw [← uniform_prob_inter_subset s (s \ t) hdiff Z z]
    unfold FiniteDistribution.hProb2
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, FiniteDistribution.uniform2, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have hProbMemT : ((FiniteDistribution.uniform2 s).hProb2 fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [DistributionIdentities.uniform_prob_eq_card_filter_div_card]
    simp only [decide_eq_true_eq]
    have hComparison3 : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨htSpec h, h⟩⟩
    rw [hComparison3]
  have hProbNotMemT : ((FiniteDistribution.uniform2 s).hProb2 fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [DistributionIdentities.uniform_prob_eq_card_filter_div_card]
    simp only [decide_eq_false_iff_not]
    have hComparison3 : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [hComparison3]
  have hNegMulLogSum : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (FiniteDistribution.uniform2 u).hProb2 fun ω => Z ω = z) =
      (#u / #s : ℝ) * (FiniteDistribution.uniform2 u).partitionEntropy Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have hImageSubset2 : (FiniteDistribution.uniform2 u).supp.image Z ⊆ S := image_subset_image hus
    rw [DistributionIdentities.entropy_eq_sum_of_image_subset _ _ hImageSubset2, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [sum_uniform_prob_eq_one u hu Z hImageSubset2, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, hProbMemT, hProbNotMemT]
  rw [sum_add_distrib, hNegMulLogSum t htSpec, hNegMulLogSum (s \ t) hdiff]
  ring

theorem partition_entropy_comp_injective3 {β : Type} (μ : FiniteDistribution Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.partitionEntropy (fun ω => f (X ω)) = μ.partitionEntropy X := by
  rw [DistributionIdentities.entropy_eq_sum_of_image_subset μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    DistributionIdentities.entropy_eq_sum_of_image_subset μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold FiniteDistribution.hProb2
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem uniform_condEntropy_membership {β : Type} (s t : Finset Ω) (htSpec : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (FiniteDistribution.uniform2 s).condEntropy X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (FiniteDistribution.uniform2 t).condEntropy X Y + (#(s \ t) / #s : ℝ) * (FiniteDistribution.uniform2 (s \ t)).condEntropy X Y := by
  unfold FiniteDistribution.condEntropy
  have hJointDist : (FiniteDistribution.uniform2 s).partitionEntropy (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (FiniteDistribution.uniform2 s).partitionEntropy (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := partition_entropy_comp_injective3 (FiniteDistribution.uniform2 s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [hJointDist, uniform_entropy_pair_membership s t htSpec (fun ω => (X ω, Y ω)), uniform_entropy_pair_membership s t htSpec Y]
  ring

end ArithmeticResults.SumProduct2.UniformSubsetEntropy
