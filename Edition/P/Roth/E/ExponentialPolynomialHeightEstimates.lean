/- Reading edition
Bounds heights and exceptional finite places of selected exponential polynomial terms and
derives an exponent estimate from a lower bound for non-torsion heights.
-/

module
public import P.Roth.P.PolynomialExponentialSumBounds
public import P.Roth.I.IntegerEvaluationHeightBound
public import P.Roth.S.ScalarHeightsAndFinitePlaceSupport
public import P.Roth.S.SingleCoordinateHeightBound
public import P.Roth.E.EmbeddingNormHeightLowerBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem relative_log_height_eq_mul_height3 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeMultiplicativeHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem affine_height_eq_log_height_div_finrank {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    absoluteLogProjectiveHeight x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [absoluteLogProjectiveHeight, relative_log_height_eq_mul_height3 hx, logHeight_eq_log_mulHeight]

private theorem singleton_form_height_eq_log_height (a : K) :
    formHeight2 ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have hNonzero : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change absoluteLogProjectiveHeight ![1, a] = _
  rw [affine_height_eq_log_height_div_finrank hNonzero, logHeight₁_eq_logHeight, logHeight_swap]

private theorem finite_pos_log_sum_le_log_height (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem affine_height_zero {n : ℕ} : absoluteLogProjectiveHeight (0 : Fin n → K) = 0 := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w (0 : Fin n → K) = 0 := fun w => by
    unfold infiniteNorm2
    simp [Real.iSup_const_zero]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : relativeMultiplicativeHeight (0 : Fin n → K) = 0 := by
    unfold relativeMultiplicativeHeight
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hI w]; exact zero_pow InfinitePlace.mult_ne_zero),
      zero_mul]
  rw [absoluteLogProjectiveHeight, h0, Real.log_zero, zero_div]

private theorem affine_height_le_log_height_div_degree {n : ℕ} (x : Fin n → K) :
    absoluteLogProjectiveHeight x ≤ logHeight x / (Module.finrank ℚ K : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, affine_height_zero]
    exact div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  · exact (affine_height_eq_log_height_div_finrank hx).le

private theorem log_height_mul_single_le {m : ℕ} (l : Fin m) (a : K) :
    logHeight (Pi.mulSingle l a : Fin m → K) ≤ logHeight₁ a := by
  have h : (Pi.mulSingle l a : Fin m → K) = ![a, 1] ∘ fun j => if j = l then 0 else 1 := by
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [Pi.mulSingle_apply, hj]
  rw [h, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

private theorem log_height_prod_le_sum {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m → K) :
    logHeight (∏ l ∈ s, f l) ≤ ∑ l ∈ s, logHeight (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le _ _).trans (by linarith)

private theorem input_height_nonneg {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ exponentialPolynomialHeight e α P := by
  unfold exponentialPolynomialHeight
  have h1 := form_height_nonneg (K := K) α
  have h2 : 0 ≤ ∑ i, formHeight2 (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => form_height_nonneg _
  linarith

private theorem form_height_le_eval_bound {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    formHeight2 α ≤ polynomialEvalHeightBound e α P k := by
  unfold polynomialEvalHeightBound exponentialPolynomialHeight
  have h1 : 0 ≤ ∑ i, formHeight2 (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => form_height_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h2 : 0 ≤ (e : ℝ) * Real.log ((k : ℝ) + 1) := mul_nonneg he (Real.log_nonneg (by linarith))
  have h3 : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

private theorem eval_height_bound_nonneg {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    0 ≤ polynomialEvalHeightBound e α P k :=
  (form_height_nonneg α).trans (form_height_le_eval_bound α P k)

private theorem eval_height_bound_le_explicit {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    polynomialEvalHeightBound e α P k ≤
      (1 + e) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1) := by
  have h0 := input_height_nonneg (e := e) α P
  have hdisc := log_abs_discr_nonneg30 (K := K)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have he : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity)
    linarith
  have hm : 0 ≤ (e : ℝ) * (exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) := mul_nonneg he0 (by linarith)
  unfold polynomialEvalHeightBound
  nlinarith

private theorem polynomial_eval_height_le_bound {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (k : ℕ) (i : Fin n) :
    formHeight2 ![(P i).eval (k : K)] ≤ polynomialEvalHeightBound e α P k := by
  have h := polynomial_eval_int_height_le K e (P i) (hP i) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [Nat.abs_cast] at h
  have hc : formHeight2 (fun j : Fin (e + 1) => (P i).coeff j) ≤ exponentialPolynomialHeight e α P := by
    unfold exponentialPolynomialHeight
    have h1 := form_height_nonneg (K := K) α
    have h2 : formHeight2 (fun j : Fin (e + 1) => (P i).coeff j) ≤
        ∑ i', formHeight2 (fun j : Fin (e + 1) => (P i').coeff j) :=
      Finset.single_le_sum (f := fun i' => formHeight2 (fun j : Fin (e + 1) => (P i').coeff j))
        (fun i' _ => form_height_nonneg _) (Finset.mem_univ i)
    linarith
  unfold polynomialEvalHeightBound
  linarith

private theorem affine_height_lower_bound {c1_2 : ℕ → ℕ} (hL : NonTorsionHeightLowerBound c1_2) {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → K} (hα : hasNondegenerateBases α) :
    1 ≤ (c1_2 (Module.finrank ℚ K) : ℝ) * absoluteLogProjectiveHeight α := by
  have hNonzero : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 := hL K _ rfl (α ⟨0, by omega⟩ / α ⟨1, by omega⟩) (div_ne_zero (hα.1 _) (hα.1 _))
    (hα.2 _ _ hNonzero)
  have h2 := (scalar_height_and_support_bounds K).2.2.2.1 n α ⟨0, by omega⟩ ⟨1, by omega⟩ (hα.1 _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private theorem selected_terms_height_upper_bound {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (hα0 : α ≠ 0) (k m : ℕ) (ι : Fin m → Fin n) :
    absoluteLogProjectiveHeight (selectedExponentialTerms α P ι k) ≤ k * absoluteLogProjectiveHeight α + m *
        polynomialEvalHeightBound e α P k := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hy : selectedExponentialTerms α P ι k = (fun l => (P (ι l)).eval (k : K)) * (α ∘ ι) ^ k := by
    funext l
    simp [selectedExponentialTerms]
  have h1 : logHeight (selectedExponentialTerms α P ι k) ≤
      logHeight (fun l => (P (ι l)).eval (k : K)) + k * logHeight α := by
    rw [hy]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_pow]
    have := logHeight_comp_le ι α
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have h3 : ∀ l, logHeight₁ ((P (ι l)).eval (k : K)) ≤
      (Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k := fun l => by
    have h := polynomial_eval_height_le_bound α P hP k (ι l)
    rw [singleton_form_height_eq_log_height, div_le_iff₀ hD] at h
    linarith
  have h2 : logHeight (fun l => (P (ι l)).eval (k : K)) ≤
      m * ((Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k) := by
    calc logHeight (fun l => (P (ι l)).eval (k : K))
        = logHeight (∏ l, Pi.mulSingle l ((P (ι l)).eval (k : K))) := by
          rw [Finset.univ_prod_mulSingle]
      _ ≤ ∑ l, logHeight (Pi.mulSingle l ((P (ι l)).eval (k : K)) : Fin m → K) :=
          log_height_prod_le_sum _ _
      _ ≤ ∑ l, logHeight₁ ((P (ι l)).eval (k : K)) :=
          Finset.sum_le_sum fun l _ => log_height_mul_single_le l _
      _ ≤ ∑ _l : Fin m, (Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k :=
          Finset.sum_le_sum fun l _ => h3 l
      _ = m * ((Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k) := by simp
  have h5 := affine_height_le_log_height_div_degree (selectedExponentialTerms α P ι k)
  have h6 : logHeight (selectedExponentialTerms α P ι k) / (Module.finrank ℚ K : ℝ) ≤
      k * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * polynomialEvalHeightBound e α P k := by
    rw [div_le_iff₀ hD]
    have e1 : ((k : ℝ) * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * polynomialEvalHeightBound e α P k) *
        (Module.finrank ℚ K : ℝ) =
        k * logHeight α + m * ((Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k) := by
      rw [add_mul, mul_assoc (k : ℝ), div_mul_cancel₀ _ hD.ne']
      ring
    rw [e1]
    linarith
  rw [affine_height_eq_log_height_div_finrank hα0]
  linarith

private theorem exponent_le_selected_terms_height {c1_2 : ℕ → ℕ} (hL : NonTorsionHeightLowerBound c1_2) {n e : ℕ} {α : Fin n → K}
    {P : Fin n → Polynomial K} (hα : hasNondegenerateBases α) (hP : ∀ i, (P i).natDegree ≤ e)
    {k m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) (hm : 2 ≤ m) :
    (k : ℝ) ≤ c1_2 (Module.finrank ℚ K) * (absoluteLogProjectiveHeight (selectedExponentialTerms α P ι k) +
        2 * polynomialEvalHeightBound e α P k) := by
  have hH := scalar_height_and_support_bounds K
  obtain ⟨l₀, l₁, hl⟩ : ∃ l₀ l₁ : Fin m, l₀ ≠ l₁ := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hNonzero : ι l₀ ≠ ι l₁ := fun h => hl (hι h)
  have ha₀ := hα.1 (ι l₀)
  have ha₁ := hα.1 (ι l₁)
  have hz₀ := hz l₀
  have hz₁ := hz l₁
  have hγ := hL K _ rfl (α (ι l₀) / α (ι l₁)) (div_ne_zero ha₀ ha₁) (hα.2 _ _ hNonzero)
  have hPowBound8 : formHeight2 ![(α (ι l₀) / α (ι l₁)) ^ k] = k * formHeight2 ![α (ι l₀) / α (ι l₁)] := by
    rw [singleton_form_height_eq_log_height, singleton_form_height_eq_log_height, logHeight₁_pow, mul_div_assoc]
  have hy₁ : selectedExponentialTerms α P ι k l₁ ≠ 0 := mul_ne_zero hz₁ (pow_ne_zero _ ha₁)
  have heq : (α (ι l₀) / α (ι l₁)) ^ k = (selectedExponentialTerms α P ι k l₀ / selectedExponentialTerms α P ι k l₁) *
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)) := by
    simp only [selectedExponentialTerms]
    rw [div_pow]
    field_simp
  have hDivEq2 : formHeight2 ![(P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)] ≤
      formHeight2 ![(P (ι l₁)).eval (k : K)] + formHeight2 ![(P (ι l₀)).eval (k : K)] := by
    have hinv : formHeight2 ![((P (ι l₀)).eval (k : K))⁻¹] = formHeight2 ![(P (ι l₀)).eval (k : K)] := by
      rw [singleton_form_height_eq_log_height, singleton_form_height_eq_log_height, logHeight₁_inv]
    rw [div_eq_mul_inv, ← hinv]
    exact hH.1 _ _
  have hAux : (k : ℝ) * formHeight2 ![α (ι l₀) / α (ι l₁)] ≤
      absoluteLogProjectiveHeight (selectedExponentialTerms α P ι k) + 2 * polynomialEvalHeightBound e α P k := by
    rw [← hPowBound8, heq]
    have h1 := hH.1 (selectedExponentialTerms α P ι k l₀ / selectedExponentialTerms α P ι k l₁)
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K))
    have h2 := hH.2.2.2.1 m (selectedExponentialTerms α P ι k) l₀ l₁ hy₁
    have h3 := polynomial_eval_height_le_bound α P hP k (ι l₀)
    have h4 := polynomial_eval_height_le_bound α P hP k (ι l₁)
    linarith
  have hc : (0 : ℝ) ≤ c1_2 (Module.finrank ℚ K) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) = k * 1 := (mul_one _).symm
    _ ≤ k * ((c1_2 (Module.finrank ℚ K) : ℝ) * formHeight2 ![α (ι l₀) / α (ι l₁)]) :=
        mul_le_mul_of_nonneg_left hγ hk
    _ = (c1_2 (Module.finrank ℚ K) : ℝ) * (k * formHeight2 ![α (ι l₀) / α (ι l₁)]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAux hc

private theorem exists_bounded_exceptional_places {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hα : ∀ i, α i ≠ 0) (hP : ∀ i, (P i).natDegree ≤ e) {k m : ℕ} (ι : Fin m → Fin n)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) :
    ∃ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (selectedExponentialTerms α P ι k l) ≠ v (selectedExponentialTerms α P ι k l')) → v ∈ T) ∧
        Real.log (placesNormProduct T) ≤ 4 * (Module.finrank ℚ K : ℝ) * m * polynomialEvalHeightBound e α P k := by
  classical
  have hH := scalar_height_and_support_bounds K
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let g : Fin m ⊕ Fin m → K := Sum.elim (fun l => α (ι l)) fun l => (P (ι l)).eval (k : K)
  have hg : ∀ q, g q ≠ 0 := by
    rintro (l | l)
    · exact hα (ι l)
    · exact hz l
  have hfin : {v : FinitePlace K | ∃ q, v (g q) ≠ 1}.Finite := by
    have hU : {v : FinitePlace K | ∃ q, v (g q) ≠ 1} =
        ⋃ q, Function.mulSupport fun v : FinitePlace K => v (g q) := by
      ext v
      simp [Function.mem_mulSupport]
    rw [hU]
    exact Set.finite_iUnion fun q => FinitePlace.hasFiniteMulSupport (hg q)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rintro v ⟨l, l', hll⟩
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ l, v (selectedExponentialTerms α P ι k l) = 1 := fun l => by
      have hLeftConstraint2 := hcon (Sum.inl l)
      have hz4 := hcon (Sum.inr l)
      simp only [g, Sum.elim_inl, Sum.elim_inr] at hLeftConstraint2 hz4
      simp only [selectedExponentialTerms, map_mul, map_pow, hLeftConstraint2, hz4, one_pow, mul_one]
    exact hll (by rw [h1 l, h1 l'])
  · let f : Fin m ⊕ Fin m → FinitePlace K → ℝ := fun q v =>
      if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0
    have hLBound : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      fun v => Real.log_natCast_nonneg _
    have hfNeZero2 : ∀ q v, 0 ≤ f q v := fun q v => by
      by_cases h : v (g q) ≠ 1
      · simp only [f, if_pos h]
        exact hLBound v
      · simp only [f, if_neg h]
        exact le_rfl
    have hsupp : ∀ q, Function.support (f q) ⊆ (hfin.toFinset : Set (FinitePlace K)) :=
      fun q v hWitness => by
        rw [Function.mem_support] at hWitness
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hcon
        apply hWitness
        have h1 : v (g q) = 1 := by
          by_contra h
          exact hcon ⟨q, h⟩
        simp [f, h1]
    have hq : ∀ q, (∑ᶠ v, f q v) ≤ 2 * (Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k := fun q => by
      have h5 := hH.2.2.2.2 (g q) (hg q)
      rw [div_le_iff₀ hD] at h5
      have hgq : formHeight2 ![g q] ≤ polynomialEvalHeightBound e α P k := by
        rcases q with l | l
        · exact (form_height_single_le K n α (ι l)).trans (form_height_le_eval_bound α P k)
        · exact polynomial_eval_height_le_bound α P hP k (ι l)
      have h6 : ∑ᶠ v, f q v ≤ 2 * formHeight2 ![g q] * (Module.finrank ℚ K : ℝ) := h5
      nlinarith
    have hLogTLe : Real.log (placesNormProduct hfin.toFinset) =
        ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold placesNormProduct
      rw [Real.log_prod]
      intro v _
      exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
    rw [hLogTLe]
    calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ ∑ v ∈ hfin.toFinset, ∑ q, f q v := Finset.sum_le_sum fun v hWitness => by
          rw [Set.Finite.mem_toFinset] at hWitness
          obtain ⟨q, hqLower⟩ := hWitness
          calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = f q v := by
                simp only [f, if_pos hqLower]
            _ ≤ ∑ q', f q' v :=
                Finset.single_le_sum (f := fun q' => f q' v) (fun q' _ => hfNeZero2 q' v) (Finset.mem_univ q)
      _ = ∑ q, ∑ v ∈ hfin.toFinset, f q v := Finset.sum_comm
      _ = ∑ q, ∑ᶠ v, f q v :=
          Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hsupp q)).symm
      _ ≤ ∑ _q : Fin m ⊕ Fin m, 2 * (Module.finrank ℚ K : ℝ) * polynomialEvalHeightBound e α P k :=
          Finset.sum_le_sum fun q _ => hq q
      _ = 4 * (Module.finrank ℚ K : ℝ) * m * polynomialEvalHeightBound e α P k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

private theorem finite_place_lower_bound (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight2 ![a])) ≤ v a := by
  classical
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hfin : (Function.mulSupport fun v' : FinitePlace K => v' a⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport hinv
  have hsupp : Function.support (fun v' : FinitePlace K => Real.posLog (v' a⁻¹)) ⊆
      ((insert v hfin.toFinset : Finset (FinitePlace K)) : Set (FinitePlace K)) := by
    intro v' hv'
    rw [Function.mem_support] at hv'
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Function.mem_mulSupport]
    right
    intro h1
    exact hv' (by rw [h1, Real.posLog_one])
  have hs : Real.posLog (v a⁻¹) ≤ ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.single_le_sum (f := fun v' : FinitePlace K => Real.posLog (v' a⁻¹))
      (fun _ _ => Real.posLog_nonneg) (Finset.mem_insert_self v _)
  have hh : ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) ≤ logHeight₁ a := by
    rw [← logHeight₁_inv a]
    exact finite_pos_log_sum_le_log_height a⁻¹
  have he : logHeight₁ a = (Module.finrank ℚ K : ℝ) * formHeight2 ![a] := by
    rw [singleton_form_height_eq_log_height]
    field_simp
  have h1 : Real.log (v a⁻¹) = -Real.log (v a) := by rw [map_inv₀, Real.log_inv]
  have h2 : Real.log (v a⁻¹) ≤ Real.posLog (v a⁻¹) := by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have hlog : -((Module.finrank ℚ K : ℝ) * formHeight2 ![a]) ≤ Real.log (v a) := by linarith
  calc Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight2 ![a])) ≤ Real.exp (Real.log (v a)) :=
        Real.exp_le_exp.mpr hlog
    _ = v a := Real.exp_log hva

theorem exponential_term_height_estimates : selectedTermHeightBounds := by
  intro c1_2 hL K _ _ n e d hd hn α P hα hP k m ι hι hz
  subst hd
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hα0 : α ≠ 0 := fun h => hα.1 ⟨0, by omega⟩ (by rw [h]; rfl)
  refine ⟨affine_height_lower_bound hL hn hα, selected_terms_height_upper_bound α P hP hα0 k m ι,
    fun hm => exponent_le_selected_terms_height hL hα hP hι hz hm, exists_bounded_exceptional_places α P hα.1 hP ι hz,
    fun w l => ?_, fun v l => ?_, eval_height_bound_nonneg α P k, eval_height_bound_le_explicit α P k⟩
  · have h := exp_neg_degree_mul_height_le_norm K w.embedding _ (hz l)
    rw [InfinitePlace.norm_embedding_eq] at h
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    exact neg_le_neg (mul_le_mul_of_nonneg_left (polynomial_eval_height_le_bound α P hP k (ι l)) hD.le)
  · refine le_trans (Real.exp_le_exp.mpr ?_) (finite_place_lower_bound v (hz l))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (polynomial_eval_height_le_bound α P hP k (ι l)) hD.le)

end ArithmeticCore.Roth2.Subspace2
