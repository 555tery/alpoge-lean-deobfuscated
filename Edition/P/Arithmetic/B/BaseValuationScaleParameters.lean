/- Reading edition
Studies valuations over L(t), showing integrality of log values on rational functions,
bounds and comparability of scale parameters, normality of the closure, and eventual
behavior of twist scales.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.BaseValuations

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem one_lt_of_negLog_neg {x : ℝ≥0} (h : size2 x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [size2] at h
  linarith

theorem lt_one_of_neg_log_pos {x : ℝ≥0} (h : 0 < size2 x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [size2] at h
  linarith

theorem mem_intermediate_field_of_mem_adjoin (N : FiniteIntermediateField L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem mem_of_mem_bot {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem alg_equiv_eq_self_of_mem_adjoin (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem valuation_algebra_map_le_one11 (b : NormalizedPlace L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem exists_int_negLog_linear (b : NormalizedPlace L t) (a : L) : ∃ n : ℤ, size2 (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (valuation_algebra_map_le_one11 b a) (one_lt_of_negLog_neg (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := lt_one_of_neg_log_pos (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, neg_log_one]
      norm_num

theorem exists_int_negLog_poly (hB : FunctionFieldBase L t) (b : NormalizedPlace L t) (p : L[X]) :
    ∃ n : ℤ, size2 (b.1 (aeval t p)) = n := by
  have := hB.baseClosed
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, size2 (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [neg_log_one]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := exists_int_negLog_linear b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        neg_log_mul ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, neg_log_zero]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem exists_int_negLog_of_mem (hB : FunctionFieldBase L t) (b : NormalizedPlace L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, size2 (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := exists_int_negLog_poly hB b r
  obtain ⟨n, hn⟩ := exists_int_negLog_poly hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, neg_log_zero]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, neg_log_zero]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    neg_log_mul ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), neg_log_inv, hm, hn]
  push_cast
  ring

theorem scaleParameter_le_one (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) : b.positiveOrderInf N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, size2 (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, mem_intermediate_field_of_mem_adjoin N (inv_mem ht), by rw [map_inv₀, neg_log_inv, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, mem_intermediate_field_of_mem_adjoin N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem scale_parameter_eq_of_comparable (N : FiniteIntermediateField L t) {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  have e : ∀ w ∈ N.1, size2 (b.1 w) = size2 (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [NormalizedPlace.positiveOrderInf]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem scaleParameter_eq_one_of_bot (hB : FunctionFieldBase L t) (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (hN : N.1 = ⊥)
    (b : NormalizedPlace L t) : b.positiveOrderInf N = 1 := by
  obtain ⟨hpos, ⟨w, hw, hLogAux⟩, -⟩ := hM.exists_local_uniformizer_pow_factorization N b
  obtain ⟨n, hn⟩ := exists_int_negLog_of_mem hB b (mem_of_mem_bot (hN ▸ hw))
  have hnNonneg : (0 : ℝ) < n := by rw [← hn, hLogAux]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast hnNonneg)
  exact le_antisymm (scaleParameter_le_one N b) (by rw [← hLogAux, hn]; exact hn1)

theorem isTorsionFree_closure : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem normal_over_adjoin (hB : FunctionFieldBase L t) : Normal L⟮t⟯ Ω := by
  have := isTorsionFree_closure (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem galois_map_mem (hB : FunctionFieldBase L t) (M : FiniteIntermediateField L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := normal_over_adjoin hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem cofinite_reduction_finset_forall3 (hM : MeanValueAxioms L t) {ι : Type} (s : Finset ι) (p : ι → NormalizedPlace L t → Prop)
    (h : ∀ i ∈ s, AlmostEverywhereOnPlaces (p i)) : AlmostEverywhereOnPlaces fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem twistScale_of_invariant (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : NormalizedPlace L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : symmetricScale N σ b = b.positiveOrderInf N := by
  classical
  rw [symmetricScale, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem twistScale_of_not_invariant (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : NormalizedPlace L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : symmetricScale N σ b = 0 := by
  classical
  rw [symmetricScale, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem eventually_twistScale_zero (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : AlmostEverywhereOnPlaces fun b => symmetricScale N σ b = 0 := by
  obtain ⟨c, hc, hNonzero⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact hNonzero (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr hNonzero, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine twistScale_of_not_invariant N σ fun imported_bound_spec => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← alg_equiv_eq_self_of_mem_adjoin σ hlt, ← map_sub, imported_bound_spec _ (sub_mem hc (mem_intermediate_field_of_mem_adjoin N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem exists_level_twistScale_const (hB : FunctionFieldBase L t) (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : FiniteIntermediateField L t, ∀ b b', NormalizedPlace.MutuallyComparable N' b b' → symmetricScale N σ b = symmetricScale N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (galois_map_mem hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [twistScale_of_invariant N σ h, twistScale_of_invariant N σ (key.1 h)]
    exact scale_parameter_eq_of_comparable N fun a ha => hs a (hNM ha)
  · rw [twistScale_of_not_invariant N σ h, twistScale_of_not_invariant N σ (mt key.2 h)]

theorem twistScale_finite_degree_steps (hB : FunctionFieldBase L t) (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : IsAdmissiblePlaceFunction (symmetricScale N σ) :=
  ⟨exists_level_twistScale_const hB hM N σ, eventually_twistScale_zero hM N σ hσ⟩

theorem twistScale_nonneg (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : NormalizedPlace L t) :
    0 ≤ symmetricScale N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [twistScale_of_invariant N σ h]
    exact (hM.exists_local_uniformizer_pow_factorization N b).1.le
  · rw [twistScale_of_not_invariant N σ h]

end ArithmeticCore.ValuedFunctionFields.Pair.BaseValuations
