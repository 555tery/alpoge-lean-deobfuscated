/- Reading edition
Combines local polynomial estimates with determinant expansions to bound specialized
values at finite and infinite places by a selected logarithmic Jacobian and coefficient
factors.
-/

module
public import P.Consequences.F.FrameLogJacobianExpansions
public import P.Consequences.S.SpecialisationOfPolynomialEvaluations
public import P.Consequences.N.NumberFieldPlaceEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
open NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta LocalDerivativeReduction

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def localCoefficientProduct {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem one_le_local_coefficient_product {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ localCoefficientProduct w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ localCoefficientProduct w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem exists_max_with_strict (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, hNonneg6, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' hNonneg6).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem aeval_aeval_sum_elim_C2 {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem aeval_mem_and_val_aeval5 {F : Type} [Field F] (z : RationalPoint2 K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [val_eq_phi_of_mem2 z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, mem_and_val_add z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, mem_and_val_mul z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem abv_monomial_le {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ localCoefficientProduct w (fun j => y (Sum.inl j)) ^ g := by
  have hdi : ∀ i, d i ≤ g := fun i => by
    by_cases hi : d i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)).trans hd
  let M : γ ⊕ σ → ℝ := Sum.elim (fun j => max 1 (w (y (Sum.inl j)))) fun _ => 1
  have hM1 : ∀ i, 1 ≤ M i := by
    rintro (j | l)
    · exact le_max_left _ _
    · exact le_rfl
  have hyAux4 : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have hProdBound : ∏ i, M i = localCoefficientProduct w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, localCoefficientProduct]
  rw [map_prod, ← hProdBound, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (hyAux4 i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_aeval_le_product_pow {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded2 g p) :
    w (aeval y p) ≤ localCoefficientProduct w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine SimultaneousNonintegrality.finite_place_sum_le w _ _
    (pow_nonneg (zero_le_one.trans (one_le_local_coefficient_product _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * localCoefficientProduct w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (abv_monomial_le w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = localCoefficientProduct w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem infinitePlace_aeval_le {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded2 g p) :
    v (aeval y p) ≤ 2 ^ g * localCoefficientProduct v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ localCoefficientProduct v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (one_le_local_coefficient_product _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * localCoefficientProduct v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (abv_monomial_le v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * localCoefficientProduct v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem polynomial_at_base_selector {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    chartLogFormCoeff ω (representativeOrZero s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else shiftedChartRatio ξ b β l := by
  unfold chartLogFormCoeff representativeOrZero
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem interpolation_entry_cases {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    augmentedChartCoeff ω lam ξ b β i t = 1 ∨ augmentedChartCoeff ω lam ξ b β i t = 0 ∨
      ∃ j l, augmentedChartCoeff ω lam ξ b β i t = chartLogFormCoeff ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [augmentedChartCoeff])
  · exact Or.inr (Or.inl (by simp [augmentedChartCoeff]))
  · exact Or.inr (Or.inl (by simp [augmentedChartCoeff]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [augmentedChartCoeff]⟩)

private theorem mem_and_val_initial_node_label (z : RationalPoint2 K F) {b : Fin (r + 1)} (hrAux3 : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    shiftedChartRatio ξ b β l ∈ z.A ∧
      z.val (shiftedChartRatio ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold shiftedChartRatio
  cases β l
  · exact ⟨hrAux3 l, rfl⟩
  · exact ⟨add_mem (one_mem _) (hrAux3 l), by rw [cond_true, cond_true, mem_and_val_add z (one_mem _) (hrAux3 l), val_one2]⟩

private theorem exists_bounded_form_coeff_evaluation {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, PolynomialOfSize g c (ω.c a b l))
    (z : RationalPoint2 K F) (hMemA : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (hrAux3 : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [hMemA j, hrAux3 i]
  obtain ⟨h1, h2⟩ := aeval_mem_and_val_aeval5 z _ hx p
  rw [← hpe, aeval_aeval_sum_elim_C2]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem val_expansion_eq (Φ : ω.GenericFrame o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : RationalPoint2 K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : ExpandsAsSum Φ lam q u₀ J) {b : Fin (r + 1)} (hXiAux2 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (hImageLogDerivMem : ∀ i t, augmentedChartCoeff ω lam ξ b β i t ∈ z.A)
    (hExists5 : ∀ τ : Fin Φ.n → Fin (r + 2), frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) *
      z.val (frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m))) := by
  have hProdBound : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmentedChartCoeff ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, augmentedChartCoeff ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m)) :=
    fun τ => prod_mem_and_val_prod z _ _ fun m _ => hImageLogDerivMem _ _
  rw [hq b β hXiAux2 hβ, (sum_mem_and_val_sum2 z _ _ fun τ _ => mul_mem (hProdBound τ).1 (hExists5 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [mem_and_val_mul z (hProdBound τ).1 (hExists5 τ), (hProdBound τ).2]

private theorem finite_place_sum_le_selected_term {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨thetaZero, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨thetaZero, ?_⟩
  rw [hf]
  refine SimultaneousNonintegrality.finite_place_sum_le w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem val_expansion_bounds (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, PolynomialOfSize g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (hMemA : ∀ j, algebraMap k K (c j) ∈ z.A)
    (hXiMem : ∀ l, ξ l ∈ z.A) (hrAux3 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : ExpandsAsSum Φ (representativeOrZero s) q u₀ J) (hProduct : q ∈ z.A)
    (hExists5 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ localCoefficientProduct w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (shiftedChartRatio ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have hzEq : w (z.val (ξ o)) = 1 := by rw [Φ.inChart.2.1, val_one2, map_one]
  obtain ⟨b, hb, hBLambdaNonneg⟩ := exists_max_with_strict (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have hZbBound : 1 ≤ w (z.val (ξ b)) := hzEq.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hZbBound; linarith
  have hXiAux2 : ξ b ≠ 0 := fun h => hzb (by rw [h, val_zero2])
  have computable_bound_principle : ∀ l, ξ l / ξ b ∈ z.A := fun l => hrAux3 b l hXiAux2
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [val_div_of_val_ne_zero z (hXiMem l) (hXiMem b) (computable_bound_principle l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, hBetaDef⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [hBetaDef]
    exact decide_eq_false fun h => h.1 hl
  have hCoord2 : ∀ l, w (z.val (shiftedChartRatio ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (shiftedChartRatio ξ b β l)) = 1) := by
    intro l
    rw [(mem_and_val_initial_node_label z computable_bound_principle β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [hBetaDef]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [hBetaDef]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := localCoefficientProduct w.1 (fun j => z.val (algebraMap k K (c j)))
  have hLower3 : 1 ≤ ν ^ g := one_le_pow₀ (one_le_local_coefficient_product _ _)
  have hScaledEq2 : ∀ j l, chartLogFormCoeff ω (representativeOrZero s) ξ b β j l ∈ z.A ∧
      w (z.val (chartLogFormCoeff ω (representativeOrZero s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, hA3, hPApply⟩ := exists_bounded_form_coeff_evaluation hc z hMemA computable_bound_principle (s j) l
    have hAAux6 : (if l ∈ ω.Λ b then (1 : K) else shiftedChartRatio ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (mem_and_val_initial_node_label z computable_bound_principle β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else shiftedChartRatio ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [val_one2, map_one], (hCoord2 l).1]
    rw [polynomial_at_base_selector]
    refine ⟨mul_mem hA3 hAAux6, ?_⟩
    rw [mem_and_val_mul z hA3 hAAux6, map_mul, hPApply]
    have hP := finite_place_aeval_le_product_pow w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans hLower3)
      _ = ν ^ g := mul_one _
  have hAction4 : ∀ i t, augmentedChartCoeff ω (representativeOrZero s) ξ b β i t ∈ z.A ∧
      w (z.val (augmentedChartCoeff ω (representativeOrZero s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases interpolation_entry_cases (ξ := ξ) (representativeOrZero s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [val_one2, map_one]; exact hLower3⟩
    · exact ⟨zero_mem _, by rw [val_zero2, map_zero]; exact zero_le_one.trans hLower3⟩
    · exact hScaledEq2 j l
  have hExp := val_expansion_eq Φ z hq hXiAux2 hβ (fun i t => (hAction4 i t).1) fun τ => hExists5 b β τ hXiAux2
  have hSignBound : 0 ≤ ν := zero_le_one.trans (one_le_local_coefficient_product _ _)
  obtain ⟨τ, hτ⟩ := finite_place_sum_le_selected_term w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (augmentedChartCoeff ω (representativeOrZero s) ξ b β (J m) (τ m)))
    (fun τ => z.val (frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg hSignBound _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (hAction4 _ _).2).trans (le_of_eq ?_)
      simp) hExp
  exact ⟨b, β, τ, hXiAux2, hτ, fun l hl o' ho' => hBLambdaNonneg (fun h0 => hl ((hCoord2 l).2 (by simp [h0]))) o' ho'⟩

theorem archimedean_val_expansion_le (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, PolynomialOfSize g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (hMemA : ∀ j, algebraMap k K (c j) ∈ z.A)
    (hXiMem : ∀ l, ξ l ∈ z.A) (hrAux3 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : ExpandsAsSum Φ (representativeOrZero s) q u₀ J) (hProduct : q ∈ z.A)
    (hExists5 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * localCoefficientProduct v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) := by
  classical
  have hzEq : v (z.val (ξ o)) = 1 := by rw [Φ.inChart.2.1, val_one2, map_one]
  obtain ⟨b, hb, -⟩ := exists_max_with_strict (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have hZbBound : 1 ≤ v (z.val (ξ b)) := hzEq.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hZbBound; linarith
  have hXiAux2 : ξ b ≠ 0 := fun h => hzb (by rw [h, val_zero2])
  have computable_bound_principle : ∀ l, ξ l / ξ b ∈ z.A := fun l => hrAux3 b l hXiAux2
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [val_div_of_val_ne_zero z (hXiMem l) (hXiMem b) (computable_bound_principle l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := localCoefficientProduct v.1 (fun j => z.val (algebraMap k K (c j)))
  have hLower3 : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (one_le_local_coefficient_product _ _))
  have hScaledEq2 : ∀ j l, chartLogFormCoeff ω (representativeOrZero s) ξ b β j l ∈ z.A ∧
      v (z.val (chartLogFormCoeff ω (representativeOrZero s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, hA3, hPApply⟩ := exists_bounded_form_coeff_evaluation hc z hMemA computable_bound_principle (s j) l
    have hAAux6 : (if l ∈ ω.Λ b then (1 : K) else shiftedChartRatio ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (mem_and_val_initial_node_label z computable_bound_principle β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else shiftedChartRatio ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [val_one2, map_one]
      · rw [(mem_and_val_initial_node_label z computable_bound_principle β l).2]
        exact hx l
    rw [polynomial_at_base_selector]
    refine ⟨mul_mem hA3 hAAux6, ?_⟩
    rw [mem_and_val_mul z hA3 hAAux6, map_mul, hPApply]
    have hP := infinitePlace_aeval_le v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans hLower3)
      _ = 2 ^ g * ν ^ g := mul_one _
  have hAction4 : ∀ i t, augmentedChartCoeff ω (representativeOrZero s) ξ b β i t ∈ z.A ∧
      v (z.val (augmentedChartCoeff ω (representativeOrZero s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases interpolation_entry_cases (ξ := ξ) (representativeOrZero s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [val_one2, map_one]; exact hLower3⟩
    · exact ⟨zero_mem _, by rw [val_zero2, map_zero]; exact zero_le_one.trans hLower3⟩
    · exact hScaledEq2 j l
  have hExp := val_expansion_eq Φ z hq hXiAux2 hβ (fun i t => (hAction4 i t).1) fun τ => hExists5 b β τ hXiAux2
  obtain ⟨τ, hτ⟩ := SimultaneousNonintegrality.exists_infinite_place_dominating_term (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (augmentedChartCoeff ω (representativeOrZero s) ξ b β (J m) (τ m)))
    (fun τ => z.val (frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (hAction4 _ _).2).trans (le_of_eq ?_)
      simp) fun _ => hExp
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, hXiAux2, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
