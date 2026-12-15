/- Reading edition
Bounds distribution errors for coprime linear combinations of uniform integer intervals,
modular transformations, and products of independently transformed coordinate blocks.
-/

module

public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxes

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxDistributions

section ImportedGeneralCase
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem map_comp_error_le_add {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : totalVariationDistance (p.map f) q ≤ ε) (h' : totalVariationDistance (q.map g) r ≤ ε') :
        totalVariationDistance (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := total_variation_map_le (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (total_variation_triangle _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem map_uniformOn_of_injOn {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniformOn_real_eq_ncard_div hA,
    uniformOn_real_eq_ncard_div (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem prod_map_left_error_le (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    totalVariationDistance ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ totalVariationDistance (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using total_variation_prod_le (p.map f) p' q q

theorem prod_map_right_error_le (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    totalVariationDistance ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ totalVariationDistance (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using total_variation_prod_le p p (q.map f) q'

theorem map_prod_reassoc_swap (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end ImportedGeneralCase

theorem map_uniform_residue_affine {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (uniformMod Q).map (fun r => (a * r + m) % Q) = uniformMod Q := by
  have hQPos : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ hQPos.ne', Int.emod_lt_of_pos _ hQPos⟩
  rw [uniformMod, map_uniformOn_of_injOn (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem sub_mod_uniform_error_le (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    totalVariationDistance (p.map fun x => (m - x) % Q) (uniformMod Q) ≤ totalVariationDistance (p.map fun x =>
        x % Q) (uniformMod Q) := by
  have := isProbabilityMeasure_uniformMod hQ
  have h := map_comp_error_le_add (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (totalVariationDistance · _) (map_uniform_residue_affine hQ (a :=
        -1) isCoprime_one_right.neg_right m)).trans (total_variation_self _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem paired_mod_sub_error_le (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    totalVariationDistance ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((uniformMod Q).prod (uniformMod Q')) ≤
      totalVariationDistance (p.map fun x => x % Q) (uniformMod Q) + totalVariationDistance (q.map fun x => x % Q') (uniformMod Q') := by
  have := isProbabilityMeasure_uniformMod hQ
  have := isProbabilityMeasure_uniformMod hQ'
  have h₀ : totalVariationDistance ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, total_variation_self]
  have h₁ := tvDist_skew_prod_le q (uniformMod Q') p (fun v x => (g v - x) % Q') ∅ (total_variation_nonneg _ _)
    fun v _ => sub_mod_uniform_error_le q hQ' (g v)
  have h₂ : totalVariationDistance (((uniformMod Q').prod p).map Prod.swap) (p.prod (uniformMod Q')) ≤
      0 := by rw [Measure.prod_swap, total_variation_self]
  have h := map_comp_error_le_add (map_comp_error_le_add (map_comp_error_le_add h₀ h₁) h₂)
      (prod_map_left_error_le p (uniformMod Q) (uniformMod Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem abs_int_div_le_exp_add_one {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hWitness : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem linear_form_quotient_box_error_le (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    totalVariationDistance (((box_estimate_of_components x).prod (box_estimate_of_components y)).map fun v =>
        ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((box_estimate_of_components (x + Real.log c)).prod (box_estimate_of_components (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbabilityMeasure_uniformMod hc1
  have h₁ := tvDist_skew_prod_le (box_estimate_of_components x) (box_estimate_of_components x)
      (box_estimate_of_components y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v hWitness =>
      (tvDist_box_translate_le x _).trans (by gcongr; exact abs_int_div_le_exp_add_one hc (not_lt.1 hWitness))
  rw [measureReal_def, PiMeasureBox.box_measure_outside_zero, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (prod_map_right_error_le (box_estimate_of_components x) (box_estimate_of_components y)
      (quotRemModel y c) _).trans (tvDist_box_divMod_le y hc)
  have h₃ : totalVariationDistance (((box_estimate_of_components x).prod (quotRemModel y c)).map (Prod.map id
      (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((box_estimate_of_components x).prod (quotRemModel y c)) ≤ 0 := by
    refine (prod_map_right_error_le _ _ _ _).trans ((prod_map_right_error_le _ _ _ _).trans ?_)
    rw [map_uniform_residue_affine hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), total_variation_self]
  have h₄ : totalVariationDistance (((box_estimate_of_components x).prod (quotRemModel y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((quotRemModel (x + Real.log c) c).prod (box_estimate_of_components (y - Real.log c))) ≤ 0 := by
    rw [map_prod_reassoc_swap, quotRemModel, add_sub_cancel_right, total_variation_self]
  have h₅ := (prod_map_left_error_le _ _ (box_estimate_of_components (y - Real.log c)) _).trans
      (tvDist_quotRemModel_reconstruct_le (x + Real.log c) hc)
  have h := map_comp_error_le_add (map_comp_error_le_add (map_comp_error_le_add (map_comp_error_le_add h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem linear_form_box_error_le (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    totalVariationDistance (((box_estimate_of_components x).prod (box_estimate_of_components y)).map fun v =>
        (c : ℤ) * v.1 + a * v.2) (box_estimate_of_components (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : totalVariationDistance (((box_estimate_of_components (x + Real.log c)).prod (box_estimate_of_components (y -
      Real.log c))).map Prod.fst)
      (box_estimate_of_components (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, total_variation_self]
  simpa only [add_zero] using map_comp_error_le_add (linear_form_quotient_box_error_le x y hc hac) h₁

theorem linear_form_pair_mod_error_le (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    totalVariationDistance (((box_estimate_of_components x).prod (box_estimate_of_components y)).map fun v =>
        ((u * v.1 + v.2) % Q, v.1 % Q')) ((uniformMod Q).prod (uniformMod Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (totalVariationDistance ((box_estimate_of_components (x + Real.log u)).map fun t => t % Q) (uniformMod Q) +
          totalVariationDistance ((box_estimate_of_components (y - Real.log u)).map fun t => t % Q') (uniformMod Q')) := by
  have := isProbabilityMeasure_uniformMod hQ
  have := isProbabilityMeasure_uniformMod hQ'
  have h := map_comp_error_le_add (linear_form_quotient_box_error_le x y hu (Nat.coprime_one_left u))
      (paired_mod_sub_error_le _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section FiniteIndexTypes
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def exists_pow_eval_lower_bound (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem map_paired_prod_eq_pi (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      exists_pow_eval_lower_bound = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : exists_pow_eval_lower_bound ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [exists_pow_eval_lower_bound, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem pi_block_map_error_le_sum (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    totalVariationDistance ((Measure.pi μ).map fun v =>
             exists_pow_eval_lower_bound (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β =>
                 ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, totalVariationDistance (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, totalVariationDistance ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := total_variation_map_le
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) exists_pow_eval_lower_bound
  rw [map_paired_prod_eq_pi, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← map_paired_prod_eq_pi μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (total_variation_prod_le _ _ _ _).trans (add_le_add (total_variation_pi_le_sum _ _) (total_variation_pi_le_sum _ _))
end FiniteIndexTypes

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxDistributions
