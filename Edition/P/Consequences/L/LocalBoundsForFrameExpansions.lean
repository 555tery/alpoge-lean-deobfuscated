/- Reading edition
Selects chart coordinates and logarithmic Jacobian determinants to bound specialised
polynomial expansions at finite and infinite places using uniform coefficient estimates.
-/

module
public import P.Consequences.F.FrameLogarithmicDeterminantExpansions
public import P.Consequences.S.SpecialisationOfPolynomialEvaluations
public import P.Consequences.N.NumberFieldPlaceEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalDerivativeReduction
open NumberField MvPolynomial ArithmeticCore.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

open Classical in
def frameCoefficients2 {n : ℕ} (ω : importedLogForms ρ) (lam : Fin n → Fin ω.g → k) : Finset k :=
  Finset.univ.image (fun p : Fin n × Fin ω.g => lam p.1 p.2) ∪
    Finset.univ.biUnion fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c p.1 p.2.1 p.2.2).support.image fun m => (ω.c p.1 p.2.1 p.2.2).coeff m

open Classical in
def frameSpecialisationSet {n : ℕ} (ω : importedLogForms ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) : Finset K :=
  Finset.univ.image ξ ∪ Finset.univ.image (fun p : Fin (r + 1) × Fin (r + 1) => ξ p.1 / ξ p.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) => shiftedChartRatio ξ p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin n × Fin (r + 1) =>
      chartLogFormCoeff ω lam ξ p.1 p.2.1 p.2.2.1 p.2.2.2)

def chartCoeffBound (ω : importedLogForms ρ) (R : ℕ) : ℝ :=
  1 + 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2

def logJacobian3 (Φ : ω.GenericFrame o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def HasLogJacobianExpansion (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmentedChartCoeff ω lam ξ b β (J m) (τ m)) *
      logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m))

private theorem exists_maximizer_preferring_predicate (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  classical
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, hNonneg6, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' hNonneg6).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

section PointedCurveExistence

open Classical

variable (ω) (ξ) {n : ℕ} (lam : Fin n → Fin ω.g → k)

private theorem coord_mem_generators (l : Fin (r + 1)) : ξ l ∈ frameSpecialisationSet ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem ξ (Finset.mem_univ l))))

private theorem ratio_mem_frame_specialisation_set (l b : Fin (r + 1)) : ξ l / ξ b ∈ frameSpecialisationSet ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(l, b), Finset.mem_univ _, rfl⟩)))

private theorem shifted_chart_ratio_mem_generators (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    shiftedChartRatio ξ b β l ∈ frameSpecialisationSet ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩))

private theorem frame_entry_mem_specialisation_set (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    chartLogFormCoeff ω lam ξ b β j l ∈ frameSpecialisationSet ω lam ξ :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, j, l), Finset.mem_univ _, rfl⟩)

private theorem lambda_mem_frame_coefficients (j : Fin n) (a : Fin ω.g) : lam j a ∈ frameCoefficients2 ω lam :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩)

private theorem coeff_mem_constants_of_mem_support {a : Fin ω.g} {b l : Fin (r + 1)} {m : Fin (r + 1) →₀ ℕ}
    (hm : m ∈ (ω.c a b l).support) :
    (ω.c a b l).coeff m ∈ frameCoefficients2 ω lam :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)

private theorem augmented_coeff_eq_one_or_zero_or_coeff (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    augmentedChartCoeff ω lam ξ b β i t = 1 ∨ augmentedChartCoeff ω lam ξ b β i t = 0 ∨
      ∃ j l, augmentedChartCoeff ω lam ξ b β i t = chartLogFormCoeff ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [augmentedChartCoeff])
  · exact Or.inr (Or.inl (by simp [augmentedChartCoeff]))
  · exact Or.inr (Or.inl (by simp [augmentedChartCoeff]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [augmentedChartCoeff]⟩)

end PointedCurveExistence

section Values

open Classical

variable {n : ℕ} {lam : Fin n → Fin ω.g → k} {F : Type} [Field F] (z : RationalPoint2 K F)
  (hG : ∀ g ∈ frameSpecialisationSet ω lam ξ, g ∈ z.A)
include hG

private theorem val_shifted_chart_ratio {b : Fin (r + 1)} (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (shiftedChartRatio ξ b β l) =
      bif β l then 1 + z.val (ξ l) / z.val (ξ b) else z.val (ξ l) / z.val (ξ b) := by
  have hq := val_div_of_val_ne_zero z (hG _ (coord_mem_generators ω ξ lam l)) (hG _ (coord_mem_generators ω ξ lam b)) (hG _ (ratio_mem_frame_specialisation_set ω ξ lam l b)) hb
  unfold shiftedChartRatio
  cases β l
  · exact hq
  · rw [cond_true, cond_true, mem_and_val_add z (one_mem _) (hG _ (ratio_mem_frame_specialisation_set ω ξ lam l b)), val_one2, hq]

private theorem interpolation_entry_mem (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    augmentedChartCoeff ω lam ξ b β i t ∈ z.A := by
  rcases augmented_coeff_eq_one_or_zero_or_coeff ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
  exacts [one_mem _, zero_mem _, hG _ (frame_entry_mem_specialisation_set ω ξ lam b β j l)]

private theorem val_frame_entry_eq_sum (hk : ∀ c : k, algebraMap k K c ∈ z.A) {b : Fin (r + 1)}
    (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    z.val (chartLogFormCoeff ω lam ξ b β j l) = ∑ a, coefficientHom2 z hk (lam j a) *
      eval₂ (coefficientHom2 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
        (if l ∈ ω.Λ b then 1 else z.val (shiftedChartRatio ξ b β l)) := by
  have hq : ∀ i, ξ i / ξ b ∈ z.A := fun i => hG _ (ratio_mem_frame_specialisation_set ω ξ lam i b)
  have hqv : (fun i => z.val (ξ i / ξ b)) = fun i => z.val (ξ i) / z.val (ξ b) :=
    funext fun i => val_div_of_val_ne_zero z (hG _ (coord_mem_generators ω ξ lam i)) (hG _ (coord_mem_generators ω ξ lam b)) (hq i) hb
  have hL : (if l ∈ ω.Λ b then (1 : K) else shiftedChartRatio ξ b β l) ∈ z.A := by
    split_ifs
    exacts [one_mem _, hG _ (shifted_chart_ratio_mem_generators ω ξ lam b β l)]
  have hvProp : z.val (if l ∈ ω.Λ b then (1 : K) else shiftedChartRatio ξ b β l) =
      if l ∈ ω.Λ b then 1 else z.val (shiftedChartRatio ξ b β l) := by
    split_ifs
    exacts [val_one2 z, rfl]
  have hP : ∀ a, aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A := fun a => (aeval_mem_and_val_aeval8 z hk _ hq _).1
  unfold chartLogFormCoeff
  rw [(sum_mem_and_val_sum2 z _ _ fun a _ => mul_mem (mul_mem (hk _) (hP a)) hL).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mem_and_val_mul z (mul_mem (hk _) (hP a)) hL, mem_and_val_mul z (hk _) (hP a), (aeval_mem_and_val_aeval8 z hk _ hq _).2, ← coefficient_hom_apply,
    hqv, hvProp]

end Values

private theorem val_eq_sum_of_log_jacobian_expansion (Φ : ω.GenericFrame o ξ) {lam : Fin Φ.n → Fin ω.g → k} {F : Type} [Field F]
    (z : RationalPoint2 K F) {q : K} {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : HasLogJacobianExpansion Φ lam q u₀ J) {b : Fin (r + 1)} (hXiAux2 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (hImageLogDerivMem : ∀ i t, augmentedChartCoeff ω lam ξ b β i t ∈ z.A)
    (hExists5 : ∀ τ : Fin Φ.n → Fin (r + 2), logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) *
      z.val (logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m))) := by
  have hProdBound : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmentedChartCoeff ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, augmentedChartCoeff ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m)) :=
    fun τ => prod_mem_and_val_prod z _ _ fun m _ => hImageLogDerivMem _ _
  rw [hq b β hXiAux2 hβ, (sum_mem_and_val_sum2 z _ _ fun τ _ => mul_mem (hProdBound τ).1 (hExists5 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [mem_and_val_mul z (hProdBound τ).1 (hExists5 τ), (hProdBound τ).2]

section PrimeUnder

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_scaled_eval_le_one {σ : Type} (w : FinitePlace F) (d : F) (f : k →+* F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m ∈ c.support, w (d * f (c.coeff m)) ≤ 1)
    (hx : ∀ l, w (x l) ≤ 1) : w (d * eval₂ f x c) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine SimultaneousNonintegrality.finite_place_sum_le w _ _ zero_le_one fun m hm => ?_
  rw [← mul_assoc, map_mul]
  have hMon : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m hm) (apply_nonneg w _) hMon

private theorem infinite_place_eval_le_coeff_sum {σ : Type} (v : InfinitePlace F) (f : k →+* F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (eval₂ f x c) ≤ ∑ m ∈ c.support, v (f (c.coeff m)) := by
  rw [MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have hMon : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) hMon

private theorem infinite_place_sum_le_sum (v : InfinitePlace F) {α : Type} (s : Finset α) (f : α → F) (c : α → ℝ)
    (h : ∀ a ∈ s, v (f a) ≤ c a) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, c a :=
  (AbsoluteValue.sum_le v.1 s f).trans (Finset.sum_le_sum h)

private theorem finite_place_scaled_product_le_one (w : FinitePlace F) {d a p l : F} (ha : w (d * a) ≤ 1)
    (hp : w (d * p) ≤ 1) (hl : w l ≤ 1) : w (d ^ 2 * (a * p * l)) ≤ 1 := by
  rw [show d ^ 2 * (a * p * l) = d * a * (d * p) * l by ring, map_mul, map_mul]
  exact mul_le_one₀ (mul_le_one₀ ha (apply_nonneg w _) hp) (apply_nonneg w _) hl

end PrimeUnder

theorem exists_finite_place_log_jacobian_bound (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ frameSpecialisationSet ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ frameCoefficients2 ω lam, ∀ w : FinitePlace F, w ((R : F) * coefficientHom2 z hk c) ≤ 1)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : HasLogJacobianExpansion Φ lam q u₀ J) (hProduct : q ∈ z.A)
    (hExists5 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * z.val q) ≤ w (z.val (logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (shiftedChartRatio ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have hzEq : w (z.val (ξ o)) = 1 := by rw [Φ.inChart.2.1, val_one2, map_one]
  obtain ⟨b, hb, hBLambdaNonneg⟩ := exists_maximizer_preferring_predicate (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have hZbBound : 1 ≤ w (z.val (ξ b)) := hzEq.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hZbBound; linarith
  have hXiAux2 : ξ b ≠ 0 := fun h => hzb (by rw [h, val_zero2])
  have hx : ∀ l, w (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, hBetaDef⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [hBetaDef]
    exact decide_eq_false fun h => h.1 hl
  have hCoord2 : ∀ l, w (z.val (shiftedChartRatio ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (shiftedChartRatio ξ b β l)) = 1) := by
    intro l
    rw [val_shifted_chart_ratio z hG hzb β l]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1
    · rw [show β l = true by rw [hBetaDef]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l) / z.val (ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l) / z.val (ξ b)) (-(z.val (ξ l) / z.val (ξ b)))
      rw [show 1 + z.val (ξ l) / z.val (ξ b) + -(z.val (ξ l) / z.val (ξ b)) = 1 by ring, map_one,
        map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [hBetaDef]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  have hRAux5 : w (R : F) ≤ 1 := SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 w
    (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
  have hScaledEq2 : ∀ j l, w ((R : F) ^ 2 * z.val (chartLogFormCoeff ω lam ξ b β j l)) ≤ 1 := by
    intro j l
    rw [val_frame_entry_eq_sum z hG hk hzb β j l, Finset.mul_sum]
    refine SimultaneousNonintegrality.finite_place_sum_le w _ _ zero_le_one fun a _ => ?_
    refine finite_place_scaled_product_le_one w (hR _ (lambda_mem_frame_coefficients ω lam j a) w)
      (finite_place_scaled_eval_le_one w _ _ _ _ (fun m hm => hR _ (coeff_mem_constants_of_mem_support ω lam hm) w) hx) ?_
    split_ifs
    · exact (map_one w).le
    · exact (hCoord2 l).1
  have hAction4 : ∀ i t, w ((R : F) ^ 2 * z.val (augmentedChartCoeff ω lam ξ b β i t)) ≤ 1 := by
    intro i t
    rcases augmented_coeff_eq_one_or_zero_or_coeff ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [val_one2, mul_one, map_pow]
      exact pow_le_one₀ (apply_nonneg w _) hRAux5
    · rw [val_zero2, mul_zero, map_zero]
      exact zero_le_one
    · exact hScaledEq2 j l
  have hExp := val_eq_sum_of_log_jacobian_expansion Φ z hq hXiAux2 hβ (interpolation_entry_mem z hG b β) (hExists5 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) ≤ 1 := by
    intro _ τ
    have hsplit : (R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m)) =
        ∏ m, ((R : F) ^ 2 * z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hsplit, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun m _ => hAction4 _ _
  have hf : ∀ _ : Unit, (R : F) ^ (2 * Φ.n) * z.val q = ∑ τ : Fin Φ.n → Fin (r + 2),
      ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) *
        z.val (logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m))) := by
    intro _
    rw [hExp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨τ, hτ⟩ := SimultaneousNonintegrality.exists_finite_place_dominating_term (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) w
    (fun _ => (R : F) ^ (2 * Φ.n) * z.val q)
    (fun _ τ => (R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) ha hf
  exact ⟨b, β, τ, hτ (), fun l hl o' ho' => hBLambdaNonneg (fun h0 => hl ((hCoord2 l).2 (by simp [h0]))) o' ho'⟩

theorem exists_infinite_place_log_jacobian_bound (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ frameSpecialisationSet ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ frameCoefficients2 ω lam, ∀ v : InfinitePlace F, v (coefficientHom2 z hk c) ≤ R)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : HasLogJacobianExpansion Φ lam q u₀ J) (hProduct : q ∈ z.A)
    (hExists5 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      v (z.val q) ≤ (((r : ℝ) + 2) * chartCoeffBound ω R) ^ Φ.n *
        v (z.val (logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) := by
  classical
  have hzEq : v (z.val (ξ o)) = 1 := by rw [Φ.inChart.2.1, val_one2, map_one]
  obtain ⟨b, hb, -⟩ := exists_maximizer_preferring_predicate (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have hZbBound : 1 ≤ v (z.val (ξ b)) := hzEq.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hZbBound; linarith
  have hXiAux2 : ξ b ≠ 0 := fun h => hzb (by rw [h, val_zero2])
  have hx : ∀ l, v (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false with hBetaDef
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  have hRBound : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  set S : ℝ := ∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hScaledEq2 : ∀ j l, v (z.val (chartLogFormCoeff ω lam ξ b β j l)) ≤ chartCoeffBound ω R := by
    intro j l
    have hPointwise : ∀ a, v (coefficientHom2 z hk (lam j a) *
        eval₂ (coefficientHom2 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
          (if l ∈ ω.Λ b then 1 else z.val (shiftedChartRatio ξ b β l))) ≤ (R : ℝ) * (S * R) := by
      intro a
      rw [map_mul, map_mul]
      have hA : v (coefficientHom2 z hk (lam j a)) ≤ R := hR _ (lambda_mem_frame_coefficients ω lam j a) v
      have hP : v (eval₂ (coefficientHom2 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) ≤ S * R := by
        refine (infinite_place_eval_le_coeff_sum v _ _ _ hx).trans ?_
        refine (Finset.sum_le_sum fun m hm => hR _ (coeff_mem_constants_of_mem_support ω lam hm) v).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hRBound
        exact Finset.single_le_sum (f := fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
          ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (a, b, l))
      have hL : v (if l ∈ ω.Λ b then 1 else z.val (shiftedChartRatio ξ b β l)) ≤ 1 := by
        split_ifs
        · exact (map_one v).le
        · rw [val_shifted_chart_ratio z hG hzb β l]
          exact hx l
      calc v (coefficientHom2 z hk (lam j a)) *
            v (eval₂ (coefficientHom2 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) *
            v (if l ∈ ω.Λ b then 1 else z.val (shiftedChartRatio ξ b β l)) ≤ (R : ℝ) * (S * R) * 1 :=
          mul_le_mul (mul_le_mul hA hP (apply_nonneg v _) hRBound) hL (apply_nonneg v _)
            (mul_nonneg hRBound (mul_nonneg hS0 hRBound))
        _ = (R : ℝ) * (S * R) := mul_one _
    rw [val_frame_entry_eq_sum z hG hk hzb β j l]
    refine (infinite_place_sum_le_sum v Finset.univ _ (fun _ => (R : ℝ) * (S * R)) fun a _ => hPointwise a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (ω.g : ℝ) * S * (R : ℝ) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (sq_nonneg _)
    have h1 : (ω.g : ℝ) * ((R : ℝ) * (S * R)) = ω.g * S * (R : ℝ) ^ 2 := by ring
    unfold chartCoeffBound
    push_cast
    rw [h1, ← hS]
    linarith
  have h1B : 1 ≤ chartCoeffBound ω R := by
    unfold chartCoeffBound
    push_cast
    rw [← hS]
    have : 0 ≤ 2 * (ω.g : ℝ) * S * (R : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hS0) (sq_nonneg _)
    linarith
  have hAction4 : ∀ i t, v (z.val (augmentedChartCoeff ω lam ξ b β i t)) ≤ chartCoeffBound ω R := by
    intro i t
    rcases augmented_coeff_eq_one_or_zero_or_coeff ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [val_one2, map_one]
      exact h1B
    · rw [val_zero2, map_zero]
      linarith
    · exact hScaledEq2 j l
  have hExp := val_eq_sum_of_log_jacobian_expansion Φ z hq hXiAux2 hβ (interpolation_entry_mem z hG b β) (hExists5 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      v (∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) ≤ chartCoeffBound ω R ^ Φ.n := by
    intro _ τ
    rw [map_prod]
    calc ∏ m, v (z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m))) ≤ ∏ _m : Fin Φ.n, chartCoeffBound ω R :=
          Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => hAction4 _ _
      _ = chartCoeffBound ω R ^ Φ.n := by simp
  obtain ⟨τ, hτ⟩ := SimultaneousNonintegrality.exists_infinite_place_dominating_term (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (augmentedChartCoeff ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)))) (chartCoeffBound ω R ^ Φ.n) ha
    (fun _ => hExp)
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, mul_pow]

end ArithmeticResults.LogCotangent2.LocalDerivativeReduction
