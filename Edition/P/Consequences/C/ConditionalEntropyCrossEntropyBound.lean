/- Reading edition
Expands entropy and conditional entropy as weighted logarithmic sums and bounds
conditional entropy using a nonnegative prediction function with fibrewise mass at most
one.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy
open Finset Real
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

theorem sum_weighted_fibres_eq (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a ∈ s.image X, g a * ∑ ω ∈ s with X ω = a, w ω = ∑ ω ∈ s, w ω * g (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]

theorem entropy_eq_sum_neg_log_prob2 (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.hProb2 fun ω' => X ω' = X ω) := by
  rw [FiniteDistribution.partitionEntropy, ← sum_weighted_fibres_eq μ.supp μ.w X (fun a => -Real.log (μ.hProb2 fun ω' => X ω' = a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, FiniteDistribution.hProb2]
  ring

theorem cond_entropy_eq_sum_log_diff2 (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) :
    μ.condEntropy X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (μ.hProb2 fun ω' => Y ω' = Y ω) - Real.log (μ.hProb2 fun ω' => X ω' = X ω ∧ Y ω' = Y ω)) := by
  rw [FiniteDistribution.condEntropy, entropy_eq_sum_neg_log_prob2, entropy_eq_sum_neg_log_prob2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  ring

theorem cond_entropy_le_cross_entropy (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.IsProbability)
    (hQ : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → ∀ a, Q a ω = Q a ω')
    (hTermNonneg3 : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hsum : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter fun ω' => Y ω' = Y ω).image X, Q a ω ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.condEntropy X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hw := hμ.1
  set hOrth3 : Ω → ℝ := fun ω => μ.hProb2 fun ω' => Y ω' = Y ω with hTerm6
  set jointMass : Ω → ℝ := fun ω => μ.hProb2 fun ω' => X ω' = X ω ∧ Y ω' = Y ω with hJointMassDef
  have hPoint4 : ∀ ω ∈ μ.supp, μ.w ω * (Real.log (hOrth3 ω) - Real.log (jointMass ω)) ≤
      μ.w ω * -Real.log (Q (X ω) ω) + (μ.w ω * (Q (X ω) ω * hOrth3 ω / jointMass ω) - μ.w ω) := by
    intro ω hω
    rcases (hw ω).eq_or_lt with h0 | hwp
    · rw [← h0]; simp
    have h1 : 0 < jointMass ω := lt_of_lt_of_le hwp
      (Finset.single_le_sum (f := μ.w) (fun i _ => hw i) (by simp [hω]))
    have h2 : jointMass ω ≤ hOrth3 ω := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω' h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) (fun i _ _ => hw i)
    have h3 := hpos ω hω hwp
    have ht : 0 < Q (X ω) ω * hOrth3 ω / jointMass ω := div_pos (mul_pos h3 (h1.trans_le h2)) h1
    have hl := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (mul_pos h3 (h1.trans_le h2)).ne' h1.ne', Real.log_mul h3.ne' (h1.trans_le h2).ne'] at hl
    nlinarith
  have hFiberSum : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * hOrth3 ω / jointMass ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp with Y ω = b, μ.w ω := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨pt2, hOmegaAux8, rfl⟩ := Finset.mem_image.mp hb
          set s := μ.supp.filter fun ω => Y ω = Y pt2 with hs
          set c : α → ℝ := fun a => ∑ ω ∈ s with X ω = a, μ.w ω with hc
          have hPointwise : ∀ ω ∈ s, μ.w ω * (Q (X ω) ω * hOrth3 ω / jointMass ω) =
              (∑ ω ∈ s, μ.w ω) * (μ.w ω * (Q (X ω) pt2 / c (X ω))) := by
            intro ω hOmegaMem10
            obtain ⟨hω, hY⟩ := Finset.mem_filter.mp hOmegaMem10
            have e1 : hOrth3 ω = ∑ ω ∈ s, μ.w ω := by
              simp only [hTerm6, FiniteDistribution.hProb2, hs, hY]
            have e2 : jointMass ω = c (X ω) := by
              simp only [hJointMassDef, FiniteDistribution.hProb2, hc, hs, Finset.filter_filter, hY]
              congr 1
              ext ω'
              simp only [Finset.mem_filter]
              tauto
            rw [e1, e2, hQ ω hω pt2 hOmegaAux8 hY]
            ring
          rw [Finset.sum_congr rfl hPointwise, ← Finset.mul_sum]
          have hP : 0 ≤ ∑ ω ∈ s, μ.w ω := Finset.sum_nonneg fun i _ => hw i
          refine mul_le_of_le_one_right hP ?_
          rw [← sum_weighted_fibres_eq s μ.w X (fun a => Q a pt2 / c a)]
          refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hsum pt2 hOmegaAux8)
          rcases eq_or_ne (c a) 0 with h | h
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, h, mul_zero]
            exact hTermNonneg3 pt2 hOmegaAux8 a
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, div_mul_cancel₀ _ h]
      _ = 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
          exact hμ.2
  rw [cond_entropy_eq_sum_log_diff2]
  calc _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (μ.w ω * (Q (X ω) ω * hOrth3 ω / jointMass ω) - μ.w ω)) := Finset.sum_le_sum hPoint4
    _ = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) +
        (∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * hOrth3 ω / jointMass ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith

theorem prod_is_probability {μ₁ : FiniteDistribution Ω₁} {μ₂ : FiniteDistribution Ω₂} (h₁ : μ₁.IsProbability)
    (h₂ : μ₂.IsProbability) : (μ₁.abelianProd μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  show ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w p.1 * μ₂.w p.2 = 1
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

theorem sum_prob_fibre_inter_le_prob (μ : FiniteDistribution Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (T : Finset α) (E : Ω → Prop) :
    ∑ a ∈ T, μ.hProb2 (fun ω => X ω = a ∧ E ω) ≤ μ.hProb2 E := by
  set s := μ.supp.filter fun ω => E ω ∧ X ω ∈ T
  have e : ∀ a ∈ T, μ.hProb2 (fun ω => X ω = a ∧ E ω) = ∑ ω ∈ s with X ω = a, μ.w ω := by
    intro a ha
    unfold FiniteDistribution.hProb2
    congr 1
    ext ω
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hE⟩; exact ⟨⟨h, hE, ha⟩, rfl⟩
    · rintro ⟨⟨h, hE, _⟩, rfl⟩; exact ⟨h, rfl, hE⟩
  rw [Finset.sum_congr rfl e]
  calc _ = ∑ ω ∈ s, μ.w ω := by
        convert Finset.sum_fiberwise_of_maps_to (g := X) (s := s) (t := T)
          (fun ω hω => by simp only [s, Finset.mem_filter] at hω; exact hω.2.2) μ.w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω h => by simp only [s, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩) (fun i _ _ => hμ i)

theorem prob_pos_of_positive_weight (μ : FiniteDistribution Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hw : 0 < μ.w ω) (hE : E ω) : 0 < μ.hProb2 E :=
  lt_of_lt_of_le hw (Finset.single_le_sum (f := μ.w) (fun i _ => hμ i)
    (by simp only [Finset.mem_filter]; exact ⟨hω, hE⟩))

theorem prob_mono6 (μ : FiniteDistribution Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun i _ _ => hμ i)

end ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy
