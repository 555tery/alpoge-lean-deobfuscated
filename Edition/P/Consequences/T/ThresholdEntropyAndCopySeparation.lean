/- Reading edition
Uses disagreement counts for half-integer thresholds and conditional entropy bounds to
obtain a lower bound on the probability that two conditional copies are separated.
-/

module
public import P.Consequences.C.ConditionalCopyDisagreement

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ThresholdSeparation
open Finset Real IntegerTailDefinitions BinaryEntropyBounds ConditionalCopyDisagreement
open scoped Classical

variable {Ω γ : Type}

theorem add_half_lt_int_iff (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem card_threshold_disagreements_le (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := add_half_lt_int_iff j a
      have e2 := add_half_lt_int_iff j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega

theorem copyFiltration_weight_nonneg (ν : FiniteDistribution Ω) (hν : ν.IsProbability) (W : Ω →
    γ) (p : Ω × Ω) : 0 ≤ (ν.copyFiltration W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem copy_separation_of_threshold_entropy (ν : FiniteDistribution Ω) (hν : ν.IsProbability) (W : Ω →
    γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (hKappaLe : 2 * κ ≤ 1) (hc : tailWeight (2 * κ) ≤ c)
    (hCardEq3 : ∀ j < r, c < ν.condEntropy (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set wittAdditionPullback := ν.copyFiltration W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => wittAdditionPullback.hProb2 (E j) with hqDef
  have hw : ∀ p, 0 ≤ wittAdditionPullback.w p := copyFiltration_weight_nonneg ν hν W
  have hq : ∀ j ∈ Finset.range r, c < tailWeight (q j) := fun j hj =>
    (hCardEq3 j (Finset.mem_range.mp hj)).trans_le (cond_entropy_le_disagreement_bound ν hν _ W)
  have hqPos2 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have hrPos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * wittAdditionPullback.hProb2 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ wittAdditionPullback.supp, wittAdditionPullback.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [hqDef, FiniteDistribution.hProb2, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have hDegree : ∑ p ∈ wittAdditionPullback.supp, wittAdditionPullback.w p = 1 := by
      have := copy_prob_true_eq_one ν hν W
      simpa [FiniteDistribution.hProb2] using this
    have h2 : ∀ p ∈ wittAdditionPullback.supp, wittAdditionPullback.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then wittAdditionPullback.w p else 0) + κ * r * wittAdditionPullback.w p := by
      intro p _
      have hN := card_threshold_disagreements_le (D p.1) (D p.2) r
      have hNLeReal : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have hNSetAux := mul_le_mul_of_nonneg_left hNLeReal (hw p)
      have hWeightMul3 : 0 ≤ κ * r * wittAdditionPullback.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have hDeltaLt2 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ wittAdditionPullback.supp, wittAdditionPullback.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ wittAdditionPullback.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then wittAdditionPullback.w p else 0) +
            κ * r * wittAdditionPullback.w p) :=
          Finset.sum_le_sum h2
      _ = r * wittAdditionPullback.hProb2 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hDegree, ← Finset.sum_filter]
          simp [FiniteDistribution.hProb2]
  have hSumInvEqOne : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hIndexJ := concaveOn_entropyGauge.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) hSumInvEqOne (fun j _ => Set.mem_Ici.mpr (hqPos2 j))
  simp only [smul_eq_mul] at hIndexJ
  have hLow4 : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * tailWeight (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * tailWeight (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, hSumInvEqOne, one_mul] at this
  have hIntegralZero : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * wittAdditionPullback.hProb2 (fun p =>
        (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * wittAdditionPullback.hProb2 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        wittAdditionPullback.hProb2 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hqPos2 j)
  have := entropyGauge_mono hm0 hIntegralZero hKappaLe
  linarith

section InfiniteDepthScaling
variable {Ω₁ Ω₂ α β : Type}

theorem prob_mono_on_supp {Ω' : Type} (ν : FiniteDistribution Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.hProb2 E ≤ ν.hProb2 F := by
  unfold FiniteDistribution.hProb2
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem prob_le_add_of_imp_or_on_supp {Ω' : Type} (ν : FiniteDistribution Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.hProb2 G ≤ ν.hProb2 E + ν.hProb2 F := by
  unfold FiniteDistribution.hProb2
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]

theorem entropyGauge_sq_le_three_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : tailWeight (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [tailWeight]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have hLogTwo3 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [tailWeight, hLogTwo3]
  nlinarith

theorem tail_prob_le_twice_condEntropy (μ : FiniteDistribution Ω₁) (hμ : μ.IsProbability) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (hTail10 : ∀ l, 2 * μ.hProb2 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.hProb2 fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.hProb2 (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine prob_le_twice_condEntropy μ hμ _ lam fun l => le_trans ?_ (hTail10 l)
  have := prob_mono_on_supp μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem scale_transfer_props (ε θ : ℝ) (hε : 0 < ε) (hLeOne : ε ≤ 1) (hθ : 0 < θ) (hGAux6 : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ →
        α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < totalAbsTailProb μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have hPos12 : 0 < t := by positivity
  have htLower : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr hThetaCoe
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.abelianProd μ₂ with hNuDef2
  have hν : ν.IsProbability := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with hcDef
  have hKappaLe : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have hCardFun2 : tailWeight (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := entropyGauge_sq_le_three_mul hPos12.le htLower
    rw [hcDef]; rw [ht] at this; linarith
  have hrSq : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.copyFiltration W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [FiniteDistribution.copyFiltration, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have hWeightLeFour := copyFiltration_weight_nonneg ν hν W
  have hFormsBaseChange : μ₁.hProb2 (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine prob_le_add_of_imp_or_on_supp μ₁ h₁.1 fun ω _ h => ?_
    rw [hrSq] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have hYTail : μ₂.hProb2 (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine prob_le_add_of_imp_or_on_supp μ₂ h₂.1 fun ω _ h => ?_
    rw [hrSq] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : FiniteDistribution Ω') (hμ : μ.IsProbability) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.hProb2 (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.hProb2 fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl < ν.condEntropy (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.hProb2 (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D hTail10 hnc hPowLe
    refine copy_separation_of_threshold_entropy ν hν W D r hr (t ^ 2 / 2) c (by positivity) hKappaLe hCardFun2 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have hjBound3 : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := tail_prob_le_twice_condEntropy μ hμ Z cl hTail10 _ hρ
    have hmono := prob_mono_on_supp μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt hjBound3 h)
    have hH : θ / 8 < μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [hcDef]; nlinarith
      linarith
  have hDiffTransfer : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.copyFiltration W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (prob_mono_on_supp _ hWeightLeFour fun p hp hle => (hD p hp) ▸ hle)
  have hSignDiff : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.copyFiltration W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have hSignDiffAux : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.copyFiltration W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hLamMedian : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.hProb2 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.hProb2 fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have hMuMedian : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.hProb2 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.hProb2 fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have hExpNeg : θ / 4 < μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold totalAbsTailProb at hThetaCoe
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases hExpNeg with h | h | h | h
  · exact hDiffTransfer (fun ω => 1 * X ω.1) (hSignDiff 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (hLamMedian 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact hDiffTransfer (fun ω => -1 * X ω.1) (hSignDiff (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (hLamMedian (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact hDiffTransfer (fun ω => 1 * Y ω.2) (hSignDiffAux 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (hMuMedian 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact hDiffTransfer (fun ω => -1 * Y ω.2) (hSignDiffAux (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (hMuMedian (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)

end InfiniteDepthScaling

end ArithmeticResults.SumProduct2.ThresholdSeparation
