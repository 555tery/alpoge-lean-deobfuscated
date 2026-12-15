/- Reading edition
Develops counting probability on a finite uniform space, including monotonicity, union
bounds, product formulas, fiber sums and invariance under bijections, and uses them for
entropy limits and small conditional entropy under rare mismatch.
-/

module
public import P.Auxiliary.F.FiniteUniformEntropyInequalities

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace AuxiliaryTheory.BinaryEncoding
open FiniteEntropy

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem pairing_indicator_eq (p : Ω → Prop) [DecidablePred p] : prob p = #(univ.filter p) / Fintype.card Ω := by
  unfold prob; congr

theorem prob_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : prob p = prob q :=
  congrArg prob (funext fun ω => propext (h ω))

theorem prob_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prob p ≤ prob q := by
  classical
  simp only [pairing_indicator_eq]; gcongr; exact h _

theorem prob_exists_finset_le_sum (s : Finset ι) (p : ι → Ω → Prop) :
    prob (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, prob (p i) := by
  classical
  simp only [pairing_indicator_eq, ← sum_div, ← Nat.cast_sum]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun ω hω => ?_).trans card_biUnion_le))
    (Nat.cast_nonneg _)
  simpa [mem_biUnion] using hω

theorem prob_comp_equiv (e : Ω ≃ Ω') (p : Ω' → Prop) : prob (fun ω => p (e ω)) = prob p := by
  classical
  simp only [pairing_indicator_eq, ← Fintype.card_subtype]
  rw [Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl), Fintype.card_congr e]

theorem prob_eq_sum_fiber_probs [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    prob (fun ω => p (A ω)) = ∑ b with p b, prob fun ω => A ω = b := by
  classical
  simp only [pairing_indicator_eq, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) fun ω hω => by simpa using hω]
  congr 2
  refine sum_congr rfl fun b hb => congrArg card ?_
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact ⟨And.right, fun h => ⟨h ▸ hb, h⟩⟩

theorem prob_singleton (sample : Ω) : prob (fun ω => ω = sample) = 1 / Fintype.card Ω := by
  classical
  rw [pairing_indicator_eq, card_eq_one.2 ⟨sample, by ext; simp⟩, Nat.cast_one]

theorem prob_comp_surjective_add_hom {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : prob (fun a => p (f a)) = prob p := by
  classical
  have hc : ∀ b, prob (fun a => f a = b) = prob (fun a => f a = 0) := fun b => by
    obtain ⟨a₀, rfl⟩ := hf b
    exact (prob_comp_equiv (Equiv.addRight a₀) _).symm.trans (prob_congr fun a => by simp)
  have h1 : (Fintype.card G' : ℝ) * prob (fun a => f a = 0) = 1 := by
    have h := prob_eq_sum_fiber_probs f (fun _ => True)
    rw [pairing_indicator_eq, filter_true_of_mem fun _ _ => trivial, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      filter_true_of_mem fun _ _ => trivial, sum_congr rfl fun b _ => hc b, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.symm
  rw [prob_eq_sum_fiber_probs f p, sum_congr rfl fun b _ => hc b, sum_const, nsmul_eq_mul, pairing_indicator_eq p,
    eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_assoc, mul_comm (prob _), h1, mul_one]

theorem prob_forall_eq_prod [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    prob (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, prob (p i) := by
  classical
  rw [pairing_indicator_eq, show (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) by
    ext; simp]
  simp [pairing_indicator_eq, prod_div_distrib]

theorem entropy_eq_sum_of_range_subset (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (prob fun ω => Y ω = a) := by
  classical
  rw [H]
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 ha; exact hs ω
  · rw [pairing_indicator_eq, filter_false_of_mem fun ω _ (h : Y ω = a) => ha (h ▸ mem_image_of_mem Y (mem_univ ω))]
    simp

theorem tendsto_entropy_comp_of_uniform [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => prob fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have hs : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem φ (mem_univ b)
  rw [funext fun k => entropy_eq_sum_of_range_subset (fun ω => φ (A k ω)) _ fun ω => hs _, entropy_eq_sum_of_range_subset φ _ hs]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  have hk : ∀ k, (prob fun ω => φ (A k ω) = a) = ∑ b with φ b = a, prob fun ω => A k ω = b :=
    fun k => prob_eq_sum_fiber_probs (A k) fun b => φ b = a
  rw [funext hk, show (prob fun b => φ b = a) = ∑ b with φ b = a, prob fun b' : β => b' = b from
    prob_eq_sum_fiber_probs id fun b => φ b = a]
  exact tendsto_finsetSum _ fun b _ => by rw [prob_singleton]; exact h b

theorem exists_perm_mismatch_le_sum_abs [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    prob (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |prob (fun ω => f ω = b) - prob fun ω => f' ω = b| := by
  classical
  set c : (Ω → β) → β → ℕ := fun g b => #(univ.filter fun ω => g ω = b) with hc
  set m : β → ℕ := fun b => min (c f b) (c f' b) with hm
  have hψ : ∀ g : Ω → β, (∀ b, m b ≤ c g b) →
      ∃ u : (Σ b, Fin (m b)) → Ω, Function.Injective u ∧ ∀ p, g (u p) = p.1 := by
    intro g hg
    have ψ := fun b => (Function.Embedding.nonempty_of_card_le (α := Fin (m b)) (β := {ω // g ω = b})
      (by simpa [Fintype.card_subtype] using hg b)).some
    refine ⟨fun p => (ψ p.1 p.2).1, ?_, fun p => (ψ p.1 p.2).2⟩
    rintro ⟨b, i⟩ ⟨b', i'⟩ hImageEq9
    have hImageEq9 : ((ψ b i) : Ω) = ψ b' i' := hImageEq9
    obtain rfl : b = b' := (ψ b i).2.symm.trans (by rw [hImageEq9]; exact (ψ b' i').2)
    exact congrArg (Sigma.mk b) ((ψ b).injective (Subtype.ext hImageEq9))
  obtain ⟨u, hu, hfu⟩ := hψ f fun b => min_le_left _ _
  obtain ⟨u', hu', hUPrimeSpec⟩ := hψ f' fun b => min_le_right _ _
  obtain ⟨g, hg⟩ := (show (Set.range u).MapsTo (Function.extend u u' id) ↑(univ : Finset Ω) from
    fun _ _ => mem_coe.2 (mem_univ _)).exists_equiv_extend_of_card_eq card_univ.symm (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hu.extend_apply, hu.extend_apply] at h
      rw [hu' h])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), ?_⟩
  have he : ∀ p, f' (g (u p)) = f (u p) := fun p => by rw [hg _ ⟨p, rfl⟩, hu.extend_apply, hUPrimeSpec, hfu]
  have hM : (#(univ.filter fun ω => f' (g ω) ≠ f ω) : ℝ) + ∑ b, (m b : ℝ) ≤ Fintype.card Ω := by
    have hR : #(univ.image u) = ∑ b, m b := by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_sigma]; simp
    rw [← Nat.cast_sum, ← hR, ← Nat.cast_add, Nat.cast_le, ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]; rintro ω hω hR
      obtain ⟨p, -, rfl⟩ := mem_image.1 hR; exact (mem_filter.1 hω).2 (he p)
  have hN : (Fintype.card Ω : ℝ) = ∑ b, (c f b : ℝ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise fun _ _ => mem_univ (f _)]
  have hSumDiffLeAbs := sum_le_sum fun b (_ : b ∈ univ) =>
    show (c f b : ℝ) - m b ≤ |(c f b : ℝ) - c f' b| by
      rw [hm, Nat.cast_min]; rcases le_total (c f b : ℝ) (c f' b) with h | h <;> simp [h, le_abs_self]
  rw [sum_sub_distrib] at hSumDiffLeAbs
  simp only [pairing_indicator_eq, ← sub_div, abs_div, Nat.abs_cast, ← sum_div]
  exact div_le_div_of_nonneg_right (by simpa using (by linarith : _ ≤ ∑ b, |(c f b : ℝ) - c f' b|))
    (Nat.cast_nonneg _)

theorem conditional_entropy_small_of_mismatch (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α) (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) →
      prob (fun ω => Y ω ≠ Z ω) ≤ δ → conditionalEntropy Y Z ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ => Real.binEntropy x + x * Real.log n) 0 :=
    (Real.binEntropy_continuous.add (continuous_id.mul continuous_const)).continuousAt
  obtain ⟨η, hη, hEtaControl⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨η / 2, half_pos hη, fun {Ω α} _ Y Z s hs hY hpr => ?_⟩
  have hq := prob_nonneg fun ω => Y ω ≠ Z ω
  have hf := hEtaControl (x := prob fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hq]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at hf
  have hLogCardLeLogN : Real.log #s ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos #s with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 hs)
  have h := prediction_error_bound_on_support Y Z id s hY
  simp only [id] at h
  nlinarith [le_abs_self (Real.binEntropy (prob fun ω => Y ω ≠ Z ω) + (prob fun ω => Y ω ≠ Z ω) * Real.log n),
    mul_le_mul_of_nonneg_left hLogCardLeLogN hq]

end AuxiliaryTheory.BinaryEncoding
