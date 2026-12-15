/- Reading edition
Constructs coefficient operators with prescribed degrees and variable actions, then bounds
dimensions of subspaces annihilated by these operators using a graded kernel.
-/

import P.PrimeSelection.O.OrderedWittOperatorPolynomialProducts

open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel ArithmeticCore.PrimeBounds.GradedOperators
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 respectsWeights coordinatesOverSlots)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial dualIndexWeight indicatorWeight2)

noncomputable section
namespace ArithmeticCore.PrimeBounds

section Reduction2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : GradedWittAction p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem weight_neg2 {V : Type} [AddCommGroup V] (wt : CoordIndex dep → V) (a : WittMultiIndex dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem remaining_weight_neg {V : Type} [AddCommGroup V] (wt : CoordIndex dep → V)
    (S : Finset (CoordIndex dep)) (t : CoordIndex dep → ℕ) :
    remainingWeight (fun β => -wt β) S t = -remainingWeight wt S t := by
  simp [remainingWeight]

omit [Fact p.Prime] [Fintype ι] in
private theorem tuple_weight_apply_eq_dual_weight (a : WittMultiIndex dep) (l : ι) :
    Finsupp.weight (coordinateWeight3 p) a l = dualIndexWeight p (indicatorWeight2 {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, coordinateWeight3, dualIndexWeight, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem remaining_tuple_weight_empty_apply (t : CoordIndex dep → ℕ) (l : ι) :
    remainingWeight (coordinateWeight3 p) ∅ t l = ∑ β ∈ coordinatesOverSlots dep {l}, scaledCoord2 p t β := by
  simp only [remainingWeight, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, coordinateWeight3, coordinatesOverSlots,
    Finset.sum_filter, scaledCoord2, indicatorWeight2]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem remainder_tuple_weight_eq {β : CoordIndex dep} {s : WittMultiIndex dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (coordinateWeight3 p) s = coordinateWeight3 p β := by
  funext l
  rw [tuple_weight_apply_eq_dual_weight]
  have hb := (Z.hChain3 β s hs).2
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [coordinateWeight3, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.hChain3 β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem tuple_exp_weight_nonneg (β : CoordIndex dep) : 0 ≤ coordinateWeight3 p β := fun l =>
  div_nonneg (by unfold indicatorWeight2; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem multiindex_tuple_weight_nonneg (a : WittMultiIndex dep) : 0 ≤ Finsupp.weight (coordinateWeight3 p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (tuple_exp_weight_nonneg β) _

omit [Fact p.Prime] in
private theorem remaining_tuple_weight_nonneg (S : Finset (CoordIndex dep)) (t : CoordIndex dep → ℕ) :
    0 ≤ remainingWeight (coordinateWeight3 p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (tuple_exp_weight_nonneg β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem singleton_dual_weight_le_total (a : WittMultiIndex dep) (l : ι) : dualIndexWeight p (indicatorWeight2 {l}) a ≤ dualIndexWeight p 1 a := by
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold indicatorWeight2; split_ifs <;> simp

private theorem coeff_proj_ne_zero_degree (a : WittMultiIndex dep) (t : CoordIndex dep → ℕ)
    (hNonzero : (flattenedGradedOperator Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    dualIndexWeight p (indicatorWeight2 {l}) a = ∑ β ∈ coordinatesOverSlots dep {l}, scaledCoord2 p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (flattenedGradedOperator Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra imported_bound_spec
    exact hNonzero (mul_proj_eq_zero_of_blocks_zero Z.G fun t' => not_not.1 fun h' => imported_bound_spec ⟨t', h'⟩)
  have h₁ := corrected_product_weight_bound Z h (coordinateWeight3 p)
    (fun β s hs => (remainder_tuple_weight_eq Z hs).ge) a t t' ht'
  have h₂ := corrected_product_weight_bound Z h (fun β => -coordinateWeight3 p β)
    (fun β s hs => by rw [weight_neg2, remainder_tuple_weight_eq Z hs]) a t t' ht'
  rw [remaining_weight_univ, add_zero, add_zero] at h₁ h₂
  rw [remaining_weight_neg, weight_neg2, neg_le_neg_iff] at h₂
  rw [← tuple_weight_apply_eq_dual_weight, ← remaining_tuple_weight_empty_apply]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem coeff_mul_generator (β : CoordIndex dep) (a : WittMultiIndex dep) (ha : dualIndexWeight p 1 a ≤ h) :
    (flattenedGradedOperator Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (flattenedGradedOperator Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (mem_level_order β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ level_order_nodup
  have hSorted : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ level_order_pairwise
  have hNodup := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at hNodup
  have hdisj := List.disjoint_of_nodup_append hNodup.2
  have hl₂ : l₂.Nodup := hNodup.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at hSorted
  have hLeBeta : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => hSorted.2.2 j hj β (by simp)
  set T := exponentCutoff p h β
  set F := correctedFactor Z h
  have hcomm : Commute (reverseProduct Z F l₁) (constantEmbedding Z (Z.ϱ (MvPolynomial.X β))) :=
    reverse_product_commute Z _ _ l₁ fun j hj =>
      corrected_factor_commute_generator Z h (fun e => hNodup.1.1 (e ▸ hj)) (hLeBeta j hj)
  have hCoeffMul : flattenedGradedOperator Z h * constantEmbedding Z (Z.ϱ (MvPolynomial.X β)) =
      operatorVariable Z β * flattenedGradedOperator Z h - reverseProduct Z F l₂ *
        ((operatorVariable Z β - constantEmbedding Z (remainderOperator Z β)) ^ (T + 1) *
          (constantEmbedding Z (slice Z β T) * reverseProduct Z F l₁)) := by
    have hCoeffSplit : flattenedGradedOperator Z h = reverseProduct Z F l₂ * F β * reverseProduct Z F l₁ := by
      rw [flattenedGradedOperator, hL, reverse_product_append]; rfl
    rw [hCoeffSplit, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (reverseProduct Z F l₂), corrected_factor_mul_generator,
      mul_sub, sub_mul, ← mul_assoc (reverseProduct Z F l₂) (operatorVariable Z β),
      ← (operator_variable_commute Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (reverseProduct Z F l₂ * ((operatorVariable Z β - constantEmbedding Z (remainderOperator Z β)) ^ (T + 1) *
      (constantEmbedding Z (slice Z β T) * reverseProduct Z F l₁))).coeff a = 0 := by
    refine eq_zero_of_blocks_zero Z.G fun t t' => not_not.1 fun hNonzero => ?_
    set S' := insert β l₁.toFinset
    have hHeightLeAll : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => hLeBeta γ (by simpa using hγ)
    have hd := fun s hs => remainder_support_avoids_insert Z hHeightLeAll (β := β) (s := s) hs
    have hA := (variable_remaining_weight_bound Z (coordinateWeight3 p) β S').sub2
      (remainder_weight_bound Z (coordinateWeight3 p) hd fun s hs => (remainder_tuple_weight_eq Z hs).ge)
    have hG := weight_lower_bound_of_nonneg (G := Z.G) (multiindex_tuple_weight_nonneg (p := p))
      (remaining_tuple_weight_nonneg (p := p) S') (constantEmbedding Z (slice Z β T) * reverseProduct Z F l₁)
    have hL₂ := reverse_product_weight_bound Z (coordinateWeight3 p) F
      (fun γ _ hγ hS => corrected_factor_weight_bound Z h _ (fun s hs => (remainder_tuple_weight_eq Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hNodup.1.2 hγ, hdisj (by simpa using hmem) hγ])
      hSorted.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSorted.2.1.1 b hb, hSorted.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' hNonzero
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := mem_level_order γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, remaining_weight_univ] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, tuple_weight_apply_eq_dual_weight, coordinateWeight3] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have hScaledEq : ((T + 1) • (indicatorWeight2 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, exponentCutoff, indicatorWeight2, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hScaledEq] at hl
    have := (singleton_dual_weight_le_total a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) hCoeffMul
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [constant_embedding_eq_single, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, operatorVariable]
  split_ifs with haBeta
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [haBeta] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 haBeta)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem remainder_total_degree_ge_two {β : CoordIndex dep} {s : WittMultiIndex dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : CoordIndex dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : dualIndexWeight p 1 s ≤
      Finsupp.weight (fun _ : CoordIndex dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (level_lt_of_mem_remainder_support Z hs hγ))
  rw [(Z.hChain3 β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem remaining_unit_weight_empty (t : CoordIndex dep → ℕ) :
    remainingWeight (fun _ : CoordIndex dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [remainingWeight]

private theorem product_difference_weight_ge_one :
    HasWeightLowerBound Z.G (fun _ : CoordIndex dep => (1 : ℝ)) (remainingWeight (fun _ => (1 : ℝ)) ∅)
      (remainingWeight (fun _ => (1 : ℝ)) Finset.univ)
      (flattenedGradedOperator Z h - reverseProduct Z (plainFactor Z h) (flattenFinEquiv dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : CoordIndex dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (remainder_total_degree_ge_two Z hs)
  have := reverse_product_difference_bound Z (fun _ => (1 : ℝ)) (correctedFactor Z h) (plainFactor Z h)
    (fun β _ hβ hS => corrected_factor_weight_bound Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => plain_factor_weight_bound Z h _ β hβ)
    (fun β _ hβ hS => factor_difference_weight_bound Z h _ zero_le_one
      (fun s hs => remainder_total_degree_ge_two Z hs) hβ hS)
    (flattenFinEquiv dep) ∅ level_order_nodup (by simp) level_order_pairwise (by simp)
  rwa [Finset.empty_union, level_order_to_finset] at this

omit [DecidableEq ι] in
private theorem ordered_index_eq_finsupp (u : CoordIndex dep → ℕ) :
    listMultiIndex (flattenFinEquiv dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [listMultiIndex, ← List.sum_toFinset _ level_order_nodup, level_order_to_finset,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem coeff_proj_of_sum_le {a u : CoordIndex dep → ℕ} (hu : ∀ β, u β ≤ exponentCutoff p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (flattenedGradedOperator Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then nuProduct Z (flattenFinEquiv dep) (fun β => exponentCutoff p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (flattenedGradedOperator Z h - reverseProduct Z (plainFactor Z h) (flattenFinEquiv dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine mul_proj_eq_zero_of_blocks_zero Z.G fun t' => not_not.1 fun hNonzero => ?_
    have key := product_difference_weight_ge_one Z h _ u t' hNonzero
    rw [remaining_weight_univ, add_zero, Finsupp.weight_eq_sum, remaining_unit_weight_empty] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (reverseProduct Z (plainFactor Z h) (flattenFinEquiv dep)) (flattenedGradedOperator Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← constant_embedding_eq_single,
    plain_product_mul_proj Z h u _ level_order_nodup, ite_eq_left (fun β _ => hu β),
    constant_embedding_eq_single, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ordered_index_eq_finsupp]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem kernel_eq_comap_bot :
    Z.kernel h = Sub.comapEnd (nuProduct Z (flattenFinEquiv dep) (exponentCutoff p h)) ⊥ := by
  rw [nu_product_perm Z level_order_perm_univ]; rfl

private theorem kernel_graded : Z.G.weightedCoeffBound (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := nu_product_shifts_grade Z (flattenFinEquiv dep) (exponentCutoff p h)
  rw [kernel_eq_comap_bot]
  exact Z.G.kernel_graded_of_intertwining (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem exponent_le_cutoff_of_weight_le {t : CoordIndex dep → ℕ} (ht : ∀ β, scaledCoord2 p t β ≤ h) (β : CoordIndex dep) :
    t β ≤ exponentCutoff p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [scaledCoord2, div_le_iff₀ hk] at this
  rw [exponentCutoff]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem dim_le_sum_kernel_components (F : Finset (CoordIndex dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ exponentCutoff p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.sub2 ↑F →
    (∀ t ∈ F, S.mapEnd ((flattenedGradedOperator Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    size2 S ≤ ∑ t ∈ F, size2 (Z.kernel h ⊓ Z.G.sub2 {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.sub_empty, le_bot_iff] at hS
    rw [hS, dim_bot, Finset.sum_empty]
  intro a s ha hsProp ih hMeasurable2 S hS hCoeffBot
  set x := (flattenedGradedOperator Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have hInsertEq : Z.G.prob ↑(insert a s) = Z.G.π a + Z.G.prob ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.setProj_union_of_disjoint (by simpa using ha), Z.G.setProj_singleton]
  have hxs : x * Z.G.prob ↑s = 0 := by
    rw [set_proj_finset_eq_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [coeff_proj_of_sum_le Z h (hMeasurable2 u (Finset.mem_insert_of_mem hu)) (hsProp u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      nuProduct Z (flattenFinEquiv dep) (fun β => exponentCutoff p h β - a β) * Z.G.π a := by
    rw [coeff_proj_of_sum_le Z h (hMeasurable2 a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : nuProduct Z (flattenFinEquiv dep) (exponentCutoff p h) = nuProduct Z (flattenFinEquiv dep) a *
      nuProduct Z (flattenFinEquiv dep) (fun β => exponentCutoff p h β - a β) := by
    rw [← nu_product_add]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (hMeasurable2 a (Finset.mem_insert_self a s) β)]
  have hMulPi : nuProduct Z (flattenFinEquiv dep) (exponentCutoff p h) * Z.G.π a =
      nuProduct Z (flattenFinEquiv dep) a * (x * Z.G.prob ↑(insert a s)) := by
    rw [hInsertEq, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.prob ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (mem_sub_iff_set_proj_fixed Z.G).1 (hS hy)
  have hZeroOn : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.mapEnd x).1 := ⟨y, hy, rfl⟩
    rw [hCoeffBot a (Finset.mem_insert_self a s), mem_bot_iff_eq_zero] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, dim_eq_endo_add_ker (Z.G.π a) S]
  refine add_le_add (dim_strictMono.monotone (le_inf ?_ ?_))
    (ih (fun t ht => hMeasurable2 t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [kernel_eq_comap_bot, Sub.mem_comapEnd, mem_bot_iff_eq_zero]
    funext i
    change (nuProduct Z (flattenFinEquiv dep) (exponentCutoff p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← mul_apply3, hMulPi, mul_apply3, mul_apply3, hfix y hy i, hZeroOn y hy i, map_zero]
  · rw [respectsWeights.sub2, Z.G.setProj_singleton]
    exact (Sub.gc_mapEnd_comapEnd _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [mem_sub_iff_set_proj_fixed]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (mem_bot_iff_eq_zero.1 (Sub.mem_comapEnd.1 hyk)) i
    rw [hInsertEq] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.prob ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.gc_mapEnd_comapEnd _).monotone_l inf_le_left).trans
      (hCoeffBot t (Finset.mem_insert_of_mem ht)).le)

private theorem dim_le_graded_kernel_inter (H : Set (CoordIndex dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, scaledCoord2 p t β ≤ h) (hS : S ≤ Z.G.sub2 H)
    (hCoeffBot : ∀ t ∈ H, S.mapEnd ((flattenedGradedOperator Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    size2 S ≤ size2 (Z.G.sub2 H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (exponentCutoff p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (CoordIndex dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (exponent_le_cutoff_of_weight_le h (hH t ht) β), ht⟩⟩
  have hMeasurable2 : ∀ t ∈ F, ∀ β, t β ≤ exponentCutoff p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS hCoeffBot ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (CoordIndex dep → ℕ))) = ↑F := by ext; simp
  calc size2 S ≤ ∑ t ∈ F, size2 (Z.kernel h ⊓ Z.G.sub2 {t}) := dim_le_sum_kernel_components Z h F hMeasurable2 S hS hCoeffBot
    _ = size2 (Z.kernel h ⊓ Z.G.sub2 ↑F) := by
      rw [← hU, (kernel_graded Z h).dim_inf_sub_finset_iUnion F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = size2 (Z.G.sub2 ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end Reduction2

theorem constructCoefficientProjections : reductionExists := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (flattenedGradedOperator Z h).coeff
     degree := coeff_proj_ne_zero_degree Z h
     linear := coeff_mul_generator Z h
     short := dim_le_graded_kernel_inter Z h }⟩

end ArithmeticCore.PrimeBounds
