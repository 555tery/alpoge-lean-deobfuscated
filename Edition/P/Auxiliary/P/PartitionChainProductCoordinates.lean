/- Reading edition
Constructs finite product coordinates whose normalized logarithmic sizes converge to
entropy drops and compares partition path models and their products with coordinate
models.
-/

module

public import P.Auxiliary.P.PartitionChainEntropyCoordinates
public import P.Auxiliary.D.DeterministicCompatibilityEquivalence
public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionModels
variable {I : Finset BinaryIndex} {j : ℕ}

structure ChainRealization (c : PartitionChain I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : CMFieldProperties2 I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logClassWordCount (c.Y i.castSucc) I j - logClassWordCount (c.Y i.succ) I j
  component2 : ∀ m ω ω', ω.component2 (c.Y m) = ω'.component2 (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem normalized_log_image_tendsto_entropy (I : Finset BinaryIndex) (Y : CoordIndex BinaryIndex) :
    Tendsto (fun j => logClassWordCount Y I j / 2 ^ j) atTop (𝓝 (partitionEntropy I Y)) := by
  obtain ⟨C, hC⟩ := log_count_entropy_error_bound I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (partitionEntropy I Y)]
  exact hC Y j hj

theorem exists_chain_realizations (c : PartitionChain I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (ChainRealization c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (ChainRealization c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := exists_partition_chain_coordinates hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((normalized_log_image_tendsto_entropy I _).sub (normalized_log_image_tendsto_entropy I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem scaled_horizontal_mem_convex_hull {S : Set EuclideanPlane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem horizontal_eq_zero_of_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlane) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace ChainRealization
variable {c : PartitionChain I} {n : Fin c.q → ℕ} (R : ChainRealization c j n) {x : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ}
include R

theorem log_image_eq_tail_sum (m : Fin (c.q + 1)) :
    logClassWordCount (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, log_class_word_count_top]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem path_cost_eq_weighted_log_sum (h : c.FrobeniusData x ξ) : scaledPathLogCount x I j = dyadicScale j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), logClassWordCount (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.log_image_eq_tail_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [scaledPathLogCount, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem coordinate_model_maps_to_path (h : c.FrobeniusData x ξ) (hx : x.IsAdapted2) : ((productConfig n j ξ).comap2 R.e).Reaches (canonicalConfig I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ minimalBreakpoints x := fun i hi =>
    h.positive_threshold_mem_breakpoints (breakpoints_valid_of_adapted hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((coordinate_model_deterministic n j ξ).comap2 R.e).commutant_bound_of_pow_sub (partition_sample_deterministic I j x (minimalBreakpoints x)) ?_ (neg_le_neg (R.path_cost_eq_weighted_log_sum h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (horizontal_eq_zero_of_eq_zero hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (horizontal_eq_zero_of_eq_zero hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have hShiftedStepEq : ω.component2 (x (ξ i)) = ω'.component2 (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at hShiftedStepEq
        exact (R.component2 m ω ω').1 hShiftedStepEq i ((hle i).2 le_rfl)

theorem path_le_coordinate_model (h : c.FrobeniusData x ξ) : (canonicalConfig I j x).IsAttachRefinement ((productConfig n j ξ).comap2 R.e) := by
  classical
  have hSupport4 : ∀ t ∈ minimalBreakpoints x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (breakpoints_subset h.positive_thresholds_are_breakpoints ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨minimalBreakpoints x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * dyadicScale j, 0], ?_, ?_⟩
  · refine (partition_sample_deterministic I j x (minimalBreakpoints x)).commutant_bound_of_pow_sub (((coordinate_model_deterministic n j ξ).comap2 R.e).attach2 _ _ _) ?_
      (neg_le_neg (R.path_cost_eq_weighted_log_sum h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (hSupport4 t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * dyadicScale j, 0] : EuclideanPlane)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (hSupport4 t t.2).1
        change ω.component2 (x t) = ω'.component2 (x t)
        rw [hm, R.component2]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * dyadicScale j, 0] : EuclideanPlane)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      scaled_horizontal_mem_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (hSupport4 t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((coordinate_model_deterministic n j ξ).comap2 R.e).eq_of_tensor_ne_zero hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem target_matches (h : c.FrobeniusData x ξ) (hx : x.IsAdapted2) : MutuallyComparable (canonicalConfig I j x) ((productConfig n j ξ).comap2 R.e) :=
  ⟨R.path_le_coordinate_model h, (R.coordinate_model_maps_to_path h hx).toAttachRefinement⟩

end ChainRealization

section glue
variable {q q' : ℕ}

def exists_pow_eval_lower_bound {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem append_apply_fin_sum_equiv {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    exists_pow_eval_lower_bound f g (finSumFinEquiv p) = Sum.elim f g p := by rw [exists_pow_eval_lower_bound, Equiv.symm_apply_apply]

theorem smul_append (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • exists_pow_eval_lower_bound f g = exists_pow_eval_lower_bound (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, append_apply_fin_sum_equiv] <;> rfl

theorem sum_fin_add_eq_sum_parts (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def appendCoordinatesEquiv : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (exists_pow_eval_lower_bound n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem append_coordinates_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    appendCoordinatesEquiv n n' ω i = appendCoordinatesEquiv n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem coordinate_mul_eqv_append (j : ℕ) (ξ : Fin q → ℝ) (compositeMap : Fin q' → ℝ) :
    ((productConfig n j ξ).mul (productConfig n' j compositeMap)).Eqv ((productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 (appendCoordinatesEquiv n n')) := by
  have h₁ := (coordinate_model_deterministic n j ξ).mul (coordinate_model_deterministic n' j compositeMap)
  have h₂ := (coordinate_model_deterministic (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 (appendCoordinatesEquiv n n')
  have hw : ((productConfig n j ξ).mul (productConfig n' j compositeMap)).w0 = (productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).w0 := by
    simp only [Compatibility.mul, productConfig, sum_fin_add_eq_sum_parts (q := q) (q' := q'), append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 (appendCoordinatesEquiv n n')).d (some (finSumFinEquiv p)) =
      ((productConfig n j ξ).mul (productConfig n' j compositeMap)).d (p.map some some) := fun p => by
    change (!₂[exists_pow_eval_lower_bound ξ compositeMap (finSumFinEquiv p) * dyadicScale j, 0] : EuclideanPlane) = _
    rw [append_apply_fin_sum_equiv]
    cases p <;> rfl
  refine ⟨h₁.commutant_bound_of_pow_sub h₂ ?_ hw.le ?_, h₂.commutant_bound_of_pow_sub h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((appendCoordinatesEquiv n n').injective (hω none rfl))
    · have := (append_coordinates_eq_iff n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((appendCoordinatesEquiv n n').injective (hω none rfl))
    · have := (append_coordinates_eq_iff n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (appendCoordinatesEquiv n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (append_coordinates_eq_iff n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem ChainRealization.exists_product_comparison_bridge {I' : Finset BinaryIndex} {c : PartitionChain I} {c' : PartitionChain I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : ChainRealization c j n) (R' : ChainRealization c' j n') {x x' : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ} {compositeMap : Fin c'.q → ℝ}
    (h : c.FrobeniusData x ξ) (h' : c'.FrobeniusData x' compositeMap) (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    ∃ e, MutuallyComparable ((canonicalConfig I j x).mul (canonicalConfig I' j x')) e ∧
      MutuallyComparable e ((productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 ((R.e.prodCongr R'.e).trans (appendCoordinatesEquiv n n'))) :=
  ⟨_, (R.target_matches h hx).mul (R'.target_matches h' hx'), ((coordinate_mul_eqv_append n n' j ξ compositeMap).1.comap2 (R.e.prodCongr R'.e)).toAttachRefinement,
    ((coordinate_mul_eqv_append n n' j ξ compositeMap).2.comap2 (R.e.prodCongr R'.e)).toAttachRefinement⟩

end AuxiliaryTheory.PlanarValuation.PartitionModels
