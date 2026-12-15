/- Reading edition
Assuming a field-specific tangent minor height bound, derives either a small vanishing
polynomial or a minor height bound, extends it to fibered products, and inducts to bound
the height gap r·η.
-/

import P.AdditionalResults.D.DiscriminantGapBoundWithHeightBudget

namespace Bound3

open HeightFunctions MvPolynomial NumberField Height Module Function Set

open private mem_support_iff_aux inr_mem_range_iff nondegenerate_combined_system local_bound_aux from P.AdditionalResults.C.CombinedSystemHeightDichotomy
open private step_bound_aux from P.AdditionalResults.D.DiscriminantGapBoundWithHeightBudget

def admissibleExtension (F : Type) [Field F] [NumberField F] (e : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, Small2 β n (ρ i)) →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Small2 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, blockLogHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, blockLogHeight β x b + t n

variable {e : ℕ → ℕ} {t : ℕ → ℝ} {τ : ℝ} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem relation_or_minor_height_bound2 (h : admissibleExtension F e t) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, Small2 β n (ρ l)) {x : ι → F} (hx : HasFiniteDegreeSteps f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Small2 (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, IsPolyBasis f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => restrictedTuple v I.1) ≤ ∑ s, blockLogHeight β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, blockLogHeight β x b + t n := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      residueRatio x (w ∘ E.symm) (ρ l) := fun w l => (derivAlong_rename E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have hDetNeZero : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← hMulVecZero]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 hDetNeZero.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, blockLogHeight (β ∘ E) (x ∘ E) b ≤ blockLogHeight β x b := fun b =>
    logHeight_le_of_entries_subset fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => small_rename_of_injective id (fun l => by simp) E.symm.injective (hρ i i.2)) (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) hDetNeZero (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine logHeight_le_of_entries_subset fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

variable {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι}
  {R : ι → MvPolynomial (Z ⊕ ι) ℤ} {z : Z → F}

theorem product_relation_or_minor_height_bound (h : admissibleExtension F e t) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, Small2 (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, Small2 Sum.isLeft n (R b))
    (hz : HasFiniteDegreeSteps a G z) {x : Fin r → ι → F} (hx : ∀ j, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ Small2 glue2 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (stableLead (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, IsPolyBasis f (fun b => stableLead z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (restrictedTuple (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) + t n := by
  classical
  have hβ : (glue2 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = glue2 := by ext1 (s | s) <;> rfl
  refine (relation_or_minor_height_bound2 (n := n) h glue2 (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (nondegenerate_combined_system hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact small_rename_of_injective (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt mem_support_iff_aux.2 hl))
    · exact small_rename_of_injective (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inr_mem_range_iff.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_specialize3, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, hWitness, hI⟩
    obtain ⟨h1, h2⟩ := local_bound_aux hz hx hWitness
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact logHeight_le_of_entries_subset fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [restrictedTuple, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have hHeightNone : blockLogHeight glue2 (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        logHeight_le_of_entries_subset (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have hHeightSome : ∀ j, blockLogHeight glue2 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        logHeight_le_of_entries_subset (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => hHeightNone).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => hHeightSome j).trans_eq (by simp)
      · exact hHeightSome j

private theorem gap_bound_by_elimination_induction (h : admissibleExtension F e t) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, IsPolyBasis f (fun b => stableLead z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (restrictedTuple v))
    {T : ℕ} (hd : HasDenseRange r T f P) (hτ : ∀ m < T, t m ≤ τ) (k : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < k → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, Small2 Sum.isLeft n (R b)) → (∀ i ∉ A, Small2 (fun _ => ()) n (G i)) →
      HasFiniteDegreeSteps (Subtype.val : A → Z) G z → (exists_power_series_correction e)^[k] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ := by
  classical
  induction k with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ k ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : exists_power_series_correction e n ≤ T := (le_iterate_correction e k _).trans hT
  have hs : n ≤ exists_power_series_correction e n := le_iterate_correction e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ Small2 glue2 (e n) H ∧ stableLead (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, hSum21⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_small_relation_of_specialize_zero h0
      (by simpa using small_rename_of_injective (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) hSum21
    obtain ⟨G', h4, h5, s, h6⟩ := exists_small_relation_nonsingular h1 h2 h3
    refine ih (exists_power_series_correction e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => structure_constant_bound_mono (hR b hb) hs) (fun i hi => ?_) (step_bound_aux hz h5 h6) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact small_rename_of_injective (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (structure_constant_bound_mono h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact structure_constant_bound_mono (hG i (by simpa [his] using hi)) hs
  have hCardLe : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := exists_finset_small_polys (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add hCardLe (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, hxSpec⟩ := hd ((S.filter fun H => H ≠ 0 ∧ Small2 glue2 (e n) H).image (stableLead (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (totalDegree_specialize_le2 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, IsBlockHomogeneous.stableLead _ this.2.1⟩)
  obtain ⟨H, h0, hH, hSum21⟩ | ⟨v, hWitness, hI⟩ := product_relation_or_minor_height_bound h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd hSum21 (hxSpec _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (restrictedTuple (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (hWitness j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [hτ n (lt_of_lt_of_le (by unfold exists_power_series_correction; omega) hT'),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hCardLe) h3]

theorem gap_mul_le_of_dense_points (h : admissibleExtension F e t) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, Small2 Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, IsPolyBasis f (fun b => stableLead z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (restrictedTuple v))
    (hd : HasDenseRange r (bound e n) f P) (hτ : ∀ m < bound e n, t m ≤ τ) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ :=
  gap_bound_by_elimination_induction h hf hμ hP hd hτ (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end Bound3
