/- Reading edition
Expands the chart of a homogeneous ternary form by binomial coefficients and bounds height
contributions to show the pushforward height is at most 6(N+1)^6 times one plus source
height.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

section Helpers
variable [NumberField F]
open NumberField Height

private lemma zero_le_ht2 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_mul_le_add (x y : F) : StatementData.ht (x * y) ≤ StatementData.ht x + StatementData.ht y := by
  unfold StatementData.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma ht_inv2 (x : F) : StatementData.ht x⁻¹ = StatementData.ht x := by
  unfold StatementData.ht
  rw [logHeight₁_inv]

private lemma ht_pow_eq_mul (x : F) (n : ℕ) : StatementData.ht (x ^ n) = n * StatementData.ht x := by
  unfold StatementData.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma ht_finset_sum_le {α : Type*} (s : Finset α) (x : α → F) :
    StatementData.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, StatementData.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hTotalWeightEqFinrank : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [hTotalWeightEqFinrank] at h
  unfold StatementData.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_nat_cast_le2 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma ht_nat_cast_le_log3 (n : ℕ) : StatementData.ht (n : F) ≤ Real.log n := by
  have h := ht_finset_sum_le (Finset.range n) (fun _ => (1 : F))
  have h1 : StatementData.ht (1 : F) = 0 := by simp [StatementData.ht]
  simpa [h1] using h

private lemma ht_nat_cast_choose_le (m j : ℕ) : StatementData.ht ((m.choose j : ℕ) : F) ≤ m := by
  refine (ht_nat_cast_le_log3 _).trans ?_
  rcases Nat.eq_zero_or_pos (m.choose j) with h | h
  · rw [h]; simp
  · have h2 : ((m.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
    have h3 := Real.log_le_log (by exact_mod_cast h) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h5 : (m : ℝ) * Real.log 2 ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Helpers

private lemma sum_exponents_eq_of_mem_support {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {m : Fin 3 →₀ ℕ}
    (hm : m ∈ G.support) : m 0 + m 1 + m 2 = N := by
  have h := hH (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)] at h
  simpa [Fin.sum_univ_three] using h

private lemma card_support_homogeneous_ternary_le {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) :
    G.support.card ≤ (N + 1) ^ 2 := by
  classical
  have : G.support.card ≤ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 2)) (by
      intro m hm
      have := sum_exponents_eq_of_mem_support hH hm
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      omega) (by
      intro m hm m' hm' h
      have h1 := sum_exponents_eq_of_mem_support hH hm
      have h2 := sum_exponents_eq_of_mem_support hH hm'
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      exacts [h.1, show m 1 = m' 1 by omega, h.2])
  simpa [Finset.card_product, sq] using this

private lemma add_pow_eq_sum_range_of_le {R : Type*} [CommSemiring R] (x y : R) {n N : ℕ} (hn : n ≤ N) :
    (x + y) ^ n = ∑ j ∈ Finset.range (N + 1), x ^ j * y ^ (n - j) * (n.choose j : R) := by
  rw [add_pow]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · simp only [Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

private lemma binary_monomial_eq_C_mul_X_pow_mul_X_pow (j k : ℕ) (a : F) :
    MvPolynomial.monomial (Finsupp.single 0 j + Finsupp.single 1 k) a =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private lemma chart_eq_sum_monomials {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) (u v : F) :
    chart2 u v G = ∑ t ∈ G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
      Polynomial.monomial (N - t.2.1 - t.2.2)
        (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
          (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * u ^ (t.1 0 - t.2.1) * ((t.1 2).choose t.2.2 : F) *
            v ^ (t.1 2 - t.2.2)))) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := sum_exponents_eq_of_mem_support hH hm
  rw [chart2, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [add_pow_eq_sum_range_of_le _ _ (show m 0 ≤ N by omega), add_pow_eq_sum_range_of_le _ _ (show m 2 ≤ N by omega),
    Finset.sum_product]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j ≤ m 0
  · by_cases hk : k ≤ m 2
    · have he : N - j - k = (m 0 - j) + m 1 + (m 2 - k) := by omega
      rw [he, binary_monomial_eq_C_mul_X_pow_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_mul, map_pow, map_natCast,
        pow_add, mul_pow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show m 2 < k by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show m 0 < j by omega)]

private lemma nested_coeff_height_sum_C_mul_sum_monomial_le [NumberField F] {ι : Type*} (T : Finset ι) (e : ι → ℕ) (f : ι → Fin 2 →₀ ℕ)
    (a : ι → F) (c : F) (P : Finset (ℕ × (Fin 2 →₀ ℕ))) (hTop2 : ∀ t ∈ T, (e t, f t) ∈ P) :
    nestedCoeffHeightSum (Polynomial.C (MvPolynomial.C c) *
             ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t))) ≤
      P.card * StatementData.ht c + ∑ t ∈ T, StatementData.ht (a t) + T.card := by
  classical
  set H := Polynomial.C (MvPolynomial.C c) *
    ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t)) with hH
  have hcoeff : ∀ p : ℕ × (Fin 2 →₀ ℕ), (H.coeff p.1).coeff p.2 = c * ∑ t ∈ T with (e t, f t) = p, a t := by
    intro p
    rw [hH, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      MvPolynomial.coeff_sum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.coeff_monomial]
    by_cases h1 : e t = p.1 <;> by_cases h2 : f t = p.2 <;>
      simp [h1, h2, MvPolynomial.coeff_monomial, Prod.ext_iff]
  have hp : ∀ p : ℕ × (Fin 2 →₀ ℕ), StatementData.ht ((H.coeff p.1).coeff p.2) ≤
      StatementData.ht c + ∑ t ∈ T with (e t, f t) = p, (StatementData.ht (a t) + 1) := by
    intro p
    rw [hcoeff]
    refine (ht_mul_le_add _ _).trans ?_
    have h := ht_finset_sum_le (T.filter fun t => (e t, f t) = p) a
    have hl := log_nat_cast_le2 (T.filter fun t => (e t, f t) = p).card
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsub : ∀ x ∈ H.support.sigma (fun i => (H.coeff i).support), (x.1, x.2) ∈ P := by
    intro x hx
    rw [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hx
    have h' : (H.coeff (x.1, x.2).1).coeff (x.1, x.2).2 ≠ 0 := hx.2
    rw [hcoeff] at h'
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h')
    rw [Finset.mem_filter] at ht
    rw [← ht.2]
    exact hTop2 t ht.1
  have hFiberSum := Finset.sum_fiberwise_of_maps_to (g := fun t => (e t, f t)) hTop2 (fun t => StatementData.ht (a t) + 1)
  calc nestedCoeffHeightSum H = ∑ x ∈ H.support.sigma (fun i => (H.coeff i).support), StatementData.ht ((H.coeff x.1).coeff x.2) := by
        simp only [D.nestedCoeffHeightSum, D.multivariateCoeffHeightSum]
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ (H.support.sigma fun i => (H.coeff i).support).image (fun x => (x.1, x.2)),
          StatementData.ht ((H.coeff p.1).coeff p.2) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
    _ ≤ ∑ p ∈ P, StatementData.ht ((H.coeff p.1).coeff p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => zero_le_ht2 _)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hsub x hx
    _ ≤ ∑ p ∈ P, (StatementData.ht c + ∑ t ∈ T with (e t, f t) = p, (StatementData.ht (a t) + 1)) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = P.card * StatementData.ht c + ∑ t ∈ T, (StatementData.ht (a t) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hFiberSum]
    _ = P.card * StatementData.ht c + ∑ t ∈ T, StatementData.ht (a t) + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring


theorem nested_coeff_height_sum_masked_pushforward_le [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : ℕ}
    (hu : u ≤ N) (hWitness : v ≤ N) : nestedCoeffHeightSum (normalizedSpecialization G u v) ≤ 6 * (N + 1) ^ 6 * (1 + multivariateCoeffHeightSum G) := by
  classical
  set c : F := MvPolynomial.eval ![(u : F), 1, (v : F)] G with hc
  obtain ⟨T, hT⟩ : ∃ T : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ),
      T = G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) := ⟨_, rfl⟩
  obtain ⟨P, hPEq⟩ : ∃ P : Finset (ℕ × (Fin 2 →₀ ℕ)), P = (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
      (fun q => (N - q.1 - q.2, Finsupp.single 0 q.1 + Finsupp.single 1 q.2)) := ⟨_, rfl⟩
  have hTop2 : ∀ t ∈ T, (N - t.2.1 - t.2.2, Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) ∈ P := by
    intro t ht
    rw [hT] at ht
    rw [hPEq]
    exact Finset.mem_image.mpr ⟨t.2, (Finset.mem_product.mp ht).2, rfl⟩
  have key := nested_coeff_height_sum_C_mul_sum_monomial_le T (fun t => N - t.2.1 - t.2.2) (fun t => Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
    (fun t => G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) c⁻¹ P hTop2
  rw [normalizedSpecialization, chart_eq_sum_monomials hH, ← hT]
  refine key.trans ?_
  rw [ht_inv2]
  have hS : (G.support.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast card_support_homogeneous_ternary_le hH
  have hPc : (P.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : P.card ≤ (N + 1) ^ 2 := by
      rw [hPEq]
      exact Finset.card_image_le.trans (by simp [Finset.card_product, sq])
    exact_mod_cast this
  have hTCard : (T.card : ℝ) = G.support.card * ((N : ℝ) + 1) ^ 2 := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hu' : StatementData.ht (u : F) ≤ N :=
    (ht_nat_cast_le_log3 u).trans ((log_nat_cast_le2 u).trans (by exact_mod_cast hu))
  have hv' : StatementData.ht (v : F) ≤ N :=
    (ht_nat_cast_le_log3 v).trans ((log_nat_cast_le2 v).trans (by exact_mod_cast hWitness))
  have hP0 : 0 ≤ multivariateCoeffHeightSum G := Finset.sum_nonneg fun m _ => zero_le_ht2 _
  have hSourceHPEqSum : multivariateCoeffHeightSum G = ∑ m ∈ G.support, StatementData.ht (G.coeff m) := rfl
  have hCEqSum : c = ∑ m ∈ G.support, G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2) := by
    rw [hc, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp
  have hc_le : StatementData.ht c ≤ G.support.card + multivariateCoeffHeightSum G + G.support.card * ((N : ℝ) * N) := by
    rw [hCEqSum]
    refine (ht_finset_sum_le _ _).trans ?_
    have h1 := log_nat_cast_le2 G.support.card
    have h2 : ∑ m ∈ G.support, StatementData.ht (G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2)) ≤
        ∑ m ∈ G.support, (StatementData.ht (G.coeff m) + (N : ℝ) * N) := by
      refine Finset.sum_le_sum fun m hm => (ht_mul_le_add _ _).trans ?_
      have hd := sum_exponents_eq_of_mem_support hH hm
      have e1 := ht_mul_le_add ((u : F) ^ m 0) ((v : F) ^ m 2)
      rw [ht_pow_eq_mul, ht_pow_eq_mul] at e1
      have p1 : ((m 0 : ℕ) : ℝ) * StatementData.ht (u : F) ≤ (m 0 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
      have p2 : ((m 2 : ℕ) : ℝ) * StatementData.ht (v : F) ≤ (m 2 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
      have hStep16 : ((m 0 : ℝ) + m 2) * N ≤ (N : ℝ) * N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m 0 + m 2 ≤ N)) (Nat.cast_nonneg _)
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hc0 := zero_le_ht2 c
  have hat : ∀ t ∈ T, StatementData.ht (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) ≤ StatementData.ht (G.coeff t.1) + ((N : ℝ) + N * N) := by
    intro t ht
    rw [hT] at ht
    have hm : t.1 ∈ G.support := (Finset.mem_product.mp ht).1
    have hd := sum_exponents_eq_of_mem_support hH hm
    have e1 := ht_mul_le_add (G.coeff t.1) (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))
    have e2 := ht_mul_le_add (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F)) ((v : F) ^ (t.1 2 - t.2.2))
    have e3 := ht_mul_le_add (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1)) ((t.1 2).choose t.2.2 : F)
    have hChoosePowProductBound := ht_mul_le_add ((t.1 0).choose t.2.1 : F) ((u : F) ^ (t.1 0 - t.2.1))
    have c1 : StatementData.ht ((t.1 0).choose t.2.1 : F) ≤ t.1 0 := ht_nat_cast_choose_le _ _
    have c2 : StatementData.ht ((t.1 2).choose t.2.2 : F) ≤ t.1 2 := ht_nat_cast_choose_le _ _
    rw [ht_pow_eq_mul] at e2 hChoosePowProductBound
    have p1 : ((t.1 0 - t.2.1 : ℕ) : ℝ) * StatementData.ht (u : F) ≤ (t.1 0 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hu' (zero_le_ht2 _) (Nat.cast_nonneg _)
    have p2 : ((t.1 2 - t.2.2 : ℕ) : ℝ) * StatementData.ht (v : F) ≤ (t.1 2 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hv' (zero_le_ht2 _) (Nat.cast_nonneg _)
    have hStep16 : ((t.1 0 : ℝ) + t.1 2) * N ≤ (N : ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N)) (Nat.cast_nonneg _)
    have hExponentSumLeN : (t.1 0 : ℝ) + t.1 2 ≤ N := by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N)
    nlinarith
  have hsum := Finset.sum_le_sum hat
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hSumTHeightEq : ∑ t ∈ T, StatementData.ht (G.coeff t.1) = ((N : ℝ) + 1) ^ 2 * multivariateCoeffHeightSum G := by
    rw [hT, Finset.sum_product, hSourceHPEqSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have A : (P.card : ℝ) * StatementData.ht c ≤ ((N : ℝ) + 1) ^ 2 *
      (G.support.card + multivariateCoeffHeightSum G + G.support.card * ((N : ℝ) * N)) :=
    mul_le_mul hPc hc_le hc0 (by positivity)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have B : (G.support.card : ℝ) * (((N : ℝ) + 1) ^ 2 * (2 + N + 2 * (N * N))) ≤
      ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) ^ 2)) := by
    refine mul_le_mul hS (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have C : ((N : ℝ) + 1) ^ 2 * multivariateCoeffHeightSum G ≤ ((N : ℝ) + 1) ^ 6 * multivariateCoeffHeightSum G :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) hP0
  rw [hTCard] at hsum ⊢
  rw [hSumTHeightEq] at hsum
  nlinarith [A, B, C, hsum, hP0]

end ArithmeticCore.ControlledApproximation.heights
