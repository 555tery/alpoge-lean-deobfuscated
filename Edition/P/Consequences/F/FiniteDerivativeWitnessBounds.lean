/- Reading edition
Converts valuation witnesses into finitely many iterated basis derivatives with uniform
lower bounds at absolute values, obtaining a sharper estimate at nonarchimedean places.
-/

module
public import P.Consequences.I.IteratedFrameDerivatives
public import P.Vojta.P.PeriodRepresentationSpecialization
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ValuationWitnessHeightReduction
open MvPolynomial ArithmeticCore.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem coeff_mem_range_of_linear_independent {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem sum_derivation_apply6 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem log_form_eq_sum_repr_mul (Φ : ω.GenericFrame o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value2 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [sum_derivation_apply6, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.coeffEq, importedLogForms.value2, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem repr_mem_range_of_values_mem_range (Φ : ω.GenericFrame o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value2 a o ξ D ∈ (algebraMap k K).range) (j : Fin Φ.n) :
    Φ.D.repr D j ∈ (algebraMap k K).range := by
  choose c hc using hD
  exact coeff_mem_range_of_linear_independent Φ.independent _ c (fun a => by rw [hc a, log_form_eq_sum_repr_mul Φ D a]) j

private theorem smul_mem_nonunits (O : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ O) (c : k) {x : K}
    (hx : x ∈ O.nonunits) : c • x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hk c))) hx

private theorem iterated_deriv_append_singleton (Φ : ω.GenericFrame o ξ) (u : List (Fin Φ.n)) (j : Fin Φ.n) (x : K) :
    iteratedDeriv3 Φ (u ++ [j]) x = iteratedDeriv3 Φ u (Φ.D j x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, iterated_deriv_cons, iterated_deriv_cons, ih]

private theorem iterated_deriv_foldr_mem_nonunits (Φ : ω.GenericFrame o ξ) (O : ValuationSubring K)
    (hk : ∀ c, algebraMap k K c ∈ O) {x : K} (hx : ∀ u, iteratedDeriv3 Φ u x ∈ O.nonunits) (w : List (Derivation k K K))
    (hw : ∀ D ∈ w, ∀ a, ω.value2 a o ξ D ∈ (algebraMap k K).range) (u : List (Fin Φ.n)) :
    iteratedDeriv3 Φ u (w.foldr (fun D f => D f) x) ∈ O.nonunits := by
  induction w generalizing u with
  | nil => exact hx u
  | cons D w ih =>
    have ih' := ih fun D' hD' => hw D' (List.mem_cons_of_mem _ hD')
    choose d hd using repr_mem_range_of_values_mem_range Φ D (hw D (by simp))
    have hD2 : ∀ y, D y = ∑ j, d j • Φ.D j y := fun y => by
      conv_lhs => rw [← Φ.D.sum_repr D]
      simp only [sum_derivation_apply6, Derivation.smul_apply, ← hd, Algebra.smul_def, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [List.foldr_cons, hD2, map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul, ← iterated_deriv_append_singleton]
      exact smul_mem_nonunits O hk _ (ih' _)

private def chartRatiosAndIteratedDerivatives (Φ : ω.GenericFrame o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (b : Fin (r + 1)) : Fin (r + 1) ⊕ (ι' × List (Fin Φ.n)) → K :=
  Sum.elim (fun l => ξ l / ξ b) fun p => iteratedDeriv3 Φ p.2 (chartEval3 ξ σ b p.1)

private theorem exists_derivative_linear_combination_eq_one (Φ : ω.GenericFrame o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.HasValuationDerivativeWitness o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (T : Finset (ι' × List (Fin Φ.n))) (c : ι' × List (Fin Φ.n) → K),
      (∀ p, c p ∈ Algebra.adjoin k (Set.range (chartRatiosAndIteratedDerivatives Φ σ b))) ∧
      ∑ p ∈ T, c p * chartRatiosAndIteratedDerivatives Φ σ b (Sum.inr p) = 1 := by
  set S := Algebra.adjoin k (Set.range (chartRatiosAndIteratedDerivatives Φ σ b))
  have hmem : ∀ v, chartRatiosAndIteratedDerivatives Φ σ b v ∈ S := fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let y : ι' × List (Fin Φ.n) → S.toSubring := fun p => ⟨_, hmem (Sum.inr p)⟩
  have h1 : (1 : S.toSubring) ∈ Ideal.span (Set.range y) := by
    by_contra h
    obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span (Set.range y))
      fun h' => h (by rw [h']; exact Submodule.mem_top)
    have hk : ∀ c, algebraMap k K c ∈ B := fun c => hAB (S.algebraMap_mem c)
    obtain ⟨i, w, hw, hWitness⟩ := hσ B b hk hb fun l => hAB (hmem (Sum.inl l))
    have h2 := iterated_deriv_foldr_mem_nonunits Φ B hk (x := chartEval3 ξ σ b i)
      (fun u => hsub ⟨y (i, u), Ideal.subset_span ⟨(i, u), rfl⟩, rfl⟩) w hw []
    rw [iterated_deriv_nil, ValuationSubring.mem_nonunits_iff] at h2
    exact not_le.mpr h2 hWitness
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support, fun p => c p, fun p => (c p).2, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Finsupp.sum, y] using this

private theorem regular_sum_value2 {F : Type} [Field F] (z : RationalPoint2 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∑ i ∈ s, g i ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  refine ⟨sum_mem h, ?_⟩
  rw [← Finset.sum_coe_sort s g, importedCharts.AdmissibleBounds.val_sum6 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.sum_coe_sort s fun i => z.val (g i)

private theorem regular_prod_value {F : Type} [Field F] (z : RationalPoint2 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∏ i ∈ s, g i ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  refine ⟨prod_mem h, ?_⟩
  rw [← Finset.prod_coe_sort s g, importedCharts.AdmissibleBounds.val_prod_of_mem3 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.prod_coe_sort s fun i => z.val (g i)

private theorem aeval_mem_and_abs_val_le_of_coeff_bound {σ' : Type} (gen : σ' → K) (P : MvPolynomial σ' k) {F : Type} [Field F]
    (z : RationalPoint2 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (hgen : ∀ v ∈ P.vars, gen v ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcs : ∀ m ∈ P.support, w (z.val (algebraMap k K (P.coeff m))) ≤ μ)
    (h1 : ∀ v ∈ P.vars, w (z.val (gen v)) ≤ 1) :
    aeval gen P ∈ z.A ∧ w (z.val (aeval gen P)) ≤ P.support.card * μ ∧
      (IsNonarchimedean w → w (z.val (aeval gen P)) ≤ μ) := by
  classical
  have hMap : ∀ m ∈ P.support, ∀ v ∈ m.support, v ∈ P.vars := fun m hm v hWitness => (mem_vars v).mpr ⟨m, hm, hWitness⟩
  set t : (σ' →₀ ℕ) → K := fun m => algebraMap k K (P.coeff m) * ∏ v ∈ m.support, gen v ^ m v with htDef
  have hP : aeval gen P = ∑ m ∈ P.support, t m := by simp only [aeval_def, eval₂_eq, t]
  have ht : ∀ m ∈ P.support, t m ∈ z.A ∧ w (z.val (t m)) ≤ μ := by
    intro m hm
    obtain ⟨hpPow, hvAux6⟩ := regular_prod_value z m.support (fun v => gen v ^ m v)
      fun v hWitness => pow_mem (hgen v (hMap m hm v hWitness)) _
    refine ⟨mul_mem (hk _) hpPow, ?_⟩
    rw [htDef, importedCharts.AdmissibleBounds.mem_and_val_mul z (hk _) hpPow, hvAux6, map_mul, map_prod]
    refine (mul_le_mul (hcs m hm) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun v hWitness => ?_)
      (Finset.prod_nonneg fun _ _ => w.nonneg _) hμ).trans (mul_one μ).le
    rw [importedCharts.AdmissibleBounds.val_pow_of_mem4 z (hgen v (hMap m hm v hWitness)), map_pow]
    exact pow_le_one₀ (w.nonneg _) (h1 v (hMap m hm v hWitness))
  obtain ⟨hOff2, hSqrtPos⟩ := regular_sum_value2 z P.support t fun m hm => (ht m hm).1
  rw [hP]
  refine ⟨hOff2, ?_, fun hna => ?_⟩
  · rw [hSqrtPos]
    calc _ ≤ ∑ m ∈ P.support, w (z.val (t m)) := w.sum_le _ _
      _ ≤ ∑ _m ∈ P.support, μ := Finset.sum_le_sum fun m hm => (ht m hm).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [hSqrtPos]
    rcases P.support.eq_empty_or_nonempty with he | hNonzero
    · rw [he, Finset.sum_empty, map_zero]
      exact hμ
    · obtain ⟨m, hm, hle⟩ := hna.finset_image_add_of_nonempty (fun m => z.val (t m)) hNonzero
      exact hle.trans (ht m hm).2

theorem exists_finite_derivative_lower_bound (Φ : ω.GenericFrame o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.HasValuationDerivativeWitness o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (Y : Finset (ι' × List (Fin Φ.n))) (𝒢 : Finset K) (cs : Finset k) (M : ℕ),
      ∀ (F : Type) [Field F] (z : ArithmeticCore.V.RationalPoint2 K F), (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ cs, w (z.val (algebraMap k K c)) ≤ μ) →
      (∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∃ y ∈ Y, 1 ≤ M * μ * w (z.val (iteratedDeriv3 Φ y.2 (chartEval3 ξ σ b y.1))) ∧
        (IsNonarchimedean w → 1 ≤ μ * w (z.val (iteratedDeriv3 Φ y.2 (chartEval3 ξ σ b y.1)))) := by
  classical
  obtain ⟨T, c, hSRel, hc1⟩ := exists_derivative_linear_combination_eq_one Φ σ hσ b hb
  set gen := chartRatiosAndIteratedDerivatives Φ σ b
  have hP : ∀ p, ∃ P : MvPolynomial (Fin (r + 1) ⊕ (ι' × List (Fin Φ.n))) k, aeval gen P = c p := fun p => by
    have := hSRel p
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hP
  refine ⟨T ∪ T.biUnion fun p => (P p).vars.toRight,
    T.image (fun p => gen (Sum.inr p)) ∪ T.biUnion (fun p => (P p).vars.image gen),
    T.biUnion (fun p => (P p).support.image (P p).coeff), 1 + ∑ p ∈ T, (P p).support.card, ?_⟩
  intro F _ z h𝒢 hk w μ hμ hcs hξ
  have hM : (1 : ℝ) ≤ ((1 + ∑ p ∈ T, (P p).support.card : ℕ) : ℝ) := by
    push_cast
    linarith [(Finset.sum_nonneg fun p _ => Nat.cast_nonneg (P p).support.card :
      (0 : ℝ) ≤ ∑ p ∈ T, ((P p).support.card : ℝ))]
  have hgA : ∀ p ∈ T, ∀ v ∈ (P p).vars, gen v ∈ z.A := fun p hp v hWitness =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hWitness⟩))
  have hyA : ∀ p ∈ T, gen (Sum.inr p) ∈ z.A := fun p hp =>
    h𝒢 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  by_cases hPowLe : ∃ p ∈ T, ∃ q ∈ (P p).vars.toRight, 1 ≤ w (z.val (gen (Sum.inr q)))
  · obtain ⟨p, hp, q, hq, h1⟩ := hPowLe
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩), ?_, fun _ => ?_⟩
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) (one_le_mul_of_one_le_of_one_le hM hμ))
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) hμ)
  push_neg at hPowLe
  have hWeightLe3 : ∀ p ∈ T, ∀ v ∈ (P p).vars, w (z.val (gen v)) ≤ 1 := by
    intro p hp v hWitness
    cases v with
    | inl l => exact hξ l
    | inr q => exact (hPowLe p hp q (Finset.mem_toRight.mpr hWitness)).le
  have hbound : ∀ p ∈ T, c p ∈ z.A ∧ w (z.val (c p)) ≤ (P p).support.card * μ ∧
      (IsNonarchimedean w → w (z.val (c p)) ≤ μ) := fun p hp => by
    rw [← hP p]
    exact aeval_mem_and_abs_val_le_of_coeff_bound gen (P p) z hk (hgA p hp) w (by linarith)
      (fun m hm => hcs _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)) (hWeightLe3 p hp)
  have hsum := regular_sum_value2 z T (fun p => c p * gen (Sum.inr p)) fun p hp => mul_mem (hbound p hp).1 (hyA p hp)
  rw [hc1, importedCharts.AdmissibleBounds.val_one2] at hsum
  have hPointwise : ∀ p ∈ T, z.val (c p * gen (Sum.inr p)) = z.val (c p) * z.val (gen (Sum.inr p)) := fun p hp =>
    importedCharts.AdmissibleBounds.mem_and_val_mul z (hbound p hp).1 (hyA p hp)
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hc1
  obtain ⟨q, hQLeT, hQMax⟩ := T.exists_max_image (fun p => w (z.val (gen (Sum.inr p)))) hT
  have hBase4 : (1 : ℝ) = w (∑ p ∈ T, z.val (c p * gen (Sum.inr p))) := by rw [← hsum.2, map_one]
  refine ⟨q, Finset.mem_union_left _ hQLeT, ?_, fun hna => ?_⟩
  · have h1 : (1 : ℝ) ≤ (∑ p ∈ T, ((P p).support.card : ℝ)) * μ * w (z.val (gen (Sum.inr q))) := by
      rw [Finset.sum_mul, Finset.sum_mul, hBase4]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [hPointwise p hp, map_mul]
      exact mul_le_mul (hbound p hp).2.1 (hQMax p hp) (w.nonneg _) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (w.nonneg _))
    push_cast
    linarith
  · obtain ⟨p, hp, hle⟩ := hna.finset_image_add_of_nonempty (fun p => z.val (c p * gen (Sum.inr p))) hT
    rw [hBase4]
    refine hle.trans ?_
    rw [hPointwise p hp, map_mul]
    exact mul_le_mul ((hbound p hp).2.2 hna) (hQMax p hp) (w.nonneg _) (by linarith)

end ValuationWitnessHeightReduction
end ArithmeticResults.LogCotangent2
