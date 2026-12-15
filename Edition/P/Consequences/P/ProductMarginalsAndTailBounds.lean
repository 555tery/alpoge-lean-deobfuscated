/- Reading edition
Proves marginal identities for finite product distributions, transfers conditional entropy
and tail functionals across projections, and establishes bounds and admissible parameters
for tail estimates.
-/

module
public import P.Consequences.C.ConditionalTailFunctionalDecay

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.DisjointDimensionProduct
open Finset Real IntegerTailDefinitions EntropyGapBounds ConditionalTailDecay
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem prob_nonneg3 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem prob_mono3 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem prob_true2 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) : μ.hProb2 (fun _ => True) = 1 := by
  unfold FiniteDistribution.hProb2
  simpa using hμ.2

private theorem support_nonempty3 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)

theorem prod_prob_rectangle (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => E ω.1 ∧ F ω.2) = μ₁.hProb2 E * μ₂.hProb2 F := by
  simp only [FiniteDistribution.hProb2, FiniteDistribution.abelianProd]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]

theorem prod_prob_fst (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => E ω.1) = μ₁.hProb2 E := by
  have h := prod_prob_rectangle μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, prob_true2 μ₂ h₂, mul_one]

theorem prod_prob_snd2 (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability) (F : Ω₂ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => F ω.2) = μ₂.hProb2 F := by
  have h := prod_prob_rectangle μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, prob_true2 μ₁ h₁, one_mul]

theorem prod_is_probability (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability)
    (h₂ : μ₂.IsProbability) : (μ₁.abelianProd μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [FiniteDistribution.abelianProd]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

private theorem image_prod_fst {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem image_prod_snd {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem partitionEntropy_prod_fst (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ :
    μ₂.IsProbability) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.abelianProd μ₂).partitionEntropy (fun ω => h ω.1) = μ₁.partitionEntropy h := by
  have hsupp : (μ₁.abelianProd μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [FiniteDistribution.partitionEntropy]
  rw [hsupp, image_prod_fst _ _ (support_nonempty3 μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (prod_prob_fst μ₁ μ₂ h₂ (fun a => h a = x))

private theorem partitionEntropy_prod_snd (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ :
    μ₁.IsProbability) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.abelianProd μ₂).partitionEntropy (fun ω => h ω.2) = μ₂.partitionEntropy h := by
  have hsupp : (μ₁.abelianProd μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [FiniteDistribution.partitionEntropy]
  rw [hsupp, image_prod_snd _ _ (support_nonempty3 μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (prod_prob_snd2 μ₁ μ₂ h₁ (fun a => h a = x))

theorem condEntropy_prod_fst (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ : μ₂.IsProbability) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.abelianProd μ₂).condEntropy (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.condEntropy f g := by
  unfold FiniteDistribution.condEntropy
  exact congrArg₂ (· - ·) (partitionEntropy_prod_fst μ₁ μ₂ h₂ (fun x => (f x, g x))) (partitionEntropy_prod_fst μ₁ μ₂ h₂ g)

theorem condEntropy_prod_snd (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.abelianProd μ₂).condEntropy (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.condEntropy f g := by
  unfold FiniteDistribution.condEntropy
  exact congrArg₂ (· - ·) (partitionEntropy_prod_snd μ₁ μ₂ h₁ (fun x => (f x, g x))) (partitionEntropy_prod_snd μ₁ μ₂ h₁ g)

theorem tailFunctional_prod_fst (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ : μ₂.IsProbability)
    (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : tailFunctional (μ₁.abelianProd μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = tailFunctional μ₁ Z lam t := by
  have hsupp : (μ₁.abelianProd μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold tailFunctional
  rw [hsupp, image_prod_fst _ _ (support_nonempty3 μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.abelianProd μ₂).hProb2 fun ω => lam ω.1 = l) = μ₁.hProb2 fun ω => lam ω = l from
      prod_prob_fst μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.abelianProd μ₂).hProb2 fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.hProb2 fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from prod_prob_fst μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]

theorem tailFunctional_prod_snd (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability)
    (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : tailFunctional (μ₁.abelianProd μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = tailFunctional μ₂ Z lam t := by
  have hsupp : (μ₁.abelianProd μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold tailFunctional
  rw [hsupp, image_prod_snd _ _ (support_nonempty3 μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.abelianProd μ₂).hProb2 fun ω => lam ω.2 = l) = μ₂.hProb2 fun ω => lam ω = l from
      prod_prob_snd2 μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.abelianProd μ₂).hProb2 fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.hProb2 fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from prod_prob_snd2 μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]

private theorem le_mul_entropyGauge_div {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * tailWeight (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := BinaryEntropyBounds.le_entropyGauge (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

theorem tail_prob_le_tailFunctional (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.hProb2 (fun ω => t < (Z ω : ℝ)) ≤ tailFunctional μ Z lam t := by
  unfold tailFunctional
  calc μ.hProb2 (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← BinaryEntropyBounds.sum_prob_event_fibers μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        le_mul_entropyGauge_div (prob_nonneg3 μ hμ _) (prob_mono3 μ hμ fun ω h => h.1)

theorem tailFunctional_antitone (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    tailFunctional μ Z lam t' ≤ tailFunctional μ Z lam t := by
  unfold tailFunctional
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg3 μ hμ _)
  have hm := prob_nonneg3 μ hμ (fun ω => lam ω = l)
  exact BinaryEntropyBounds.entropyGauge_mono (div_nonneg (prob_nonneg3 μ hμ _) hm)
    (div_le_div_of_nonneg_right (prob_mono3 μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (prob_mono3 μ hμ fun ω hω => hω.1) hm)

theorem entropyGauge_le_three_mul_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    tailWeight x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [tailWeight]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have hLeOne2 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have hAux : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [hlog]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold tailWeight
  linarith

theorem exists_admissible_tail_parameter {ε : ℝ} (hε : 0 < ε) (hLeOne : ε ≤ 1) : ∃ θ : ℝ, AdmissibleEntropyParameters ε θ := by
  have hLBound : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have hTauNonneg : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have hPowLe7 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [hPowLe7]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : tailWeight (3 * c) ≤ ε / 3072 := by
    calc tailWeight (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          entropyGauge_le_three_mul_sqrt (by positivity) (by linarith)
      _ = ε / 3072 := by rw [hPowLe7, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → tailWeight y ≤ ε / 3072 := fun y hy h =>
    (BinaryEntropyBounds.entropyGauge_mono hy h (by linarith)).trans hφ
  have hDivEq2 : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold AdmissibleEntropyParameters
  refine ⟨by positivity, by nlinarith, ?_, τ, hTauNonneg, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [hDivEq2]
    nlinarith
  · rw [hDivEq2]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith

end ArithmeticResults.SumProduct2.DisjointDimensionProduct
