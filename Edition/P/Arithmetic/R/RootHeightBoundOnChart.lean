/- Reading edition
Bounds the height of a root of a monic equation by log N plus coefficient heights, and
combines this with homogeneous evaluation estimates to bound the height of s at chart
points (1, s, t).
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

section HeightBounds7
open Height AdmissibleAbsValues

private lemma root_eq_neg_sum_div_pow {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K) {s : K} (hs : s ≠ 0)
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    s = -∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l) := by
  have hp : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs
  have key : (s + ∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) * s ^ (N - 1) = 0 := by
    rw [add_mul, Finset.sum_mul, ← h]
    congr 1
    · rw [← pow_succ']
      congr 1
      omega
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < N := Finset.mem_range.mp hl
      have hsplit : s ^ (N - 1) = s ^ (N - 1 - l) * s ^ l := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h0 := (mul_eq_zero.mp key).resolve_right hp
  linear_combination h0

private lemma max_abs_root_le_of_sum_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) {c : ℝ} (hc : 1 ≤ c)
    (hsum : ∀ x : ℕ → K,
      max (v (∑ l ∈ Finset.range N, x l)) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (x l)) 1) :
    max (v s) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (b l)) 1 := by
  have h1 : 1 ≤ ∏ l ∈ Finset.range N, max (v (b l)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  rcases le_or_gt (v s) 1 with hs1 | hs1
  · rw [max_eq_right hs1]
    nlinarith
  have hs : s ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs1
    linarith
  have hVEq : v s = v (∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) := by
    conv_lhs => rw [root_eq_neg_sum_div_pow hN b hs h]
    exact map_neg_eq_map v _
  rw [hVEq]
  refine (hsum _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => zero_le_one.trans (le_max_right _ _)) fun l _ => ?_) (zero_le_one.trans hc))
  refine max_le_max ?_ le_rfl
  rw [map_div₀, map_pow]
  exact div_le_self (v.nonneg _) (one_le_pow₀ hs1.le)

open Finset Multiset in
private lemma mul_height_root_le_of_pos_degree2 {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    mulHeight₁ s ≤ (N : ℝ) ^ totalWeight K * ∏ l ∈ Finset.range N, mulHeight₁ (b l) := by
  have hNonzero : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hc : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [mulHeight₁_eq, totalWeight]
  rw [prod_mul_distrib, ← prod_replicate, ← map_const, ← finprod_prod_comm _ _ (by fun_prop),
    ← prod_map_prod, ← mul_assoc, ← prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact prod_map_nonneg fun _ h ↦ by positivity
  · exact prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦
      max_abs_root_le_of_sum_bound v hN b h hc fun x => by
        have := Finset.max_abv_sum_one_le v hNonzero x
        rwa [Finset.card_range] at this
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <| fun v ↦ by
      have := max_abs_root_le_of_sum_bound v.val hN b h le_rfl fun x => by
        rw [one_mul]
        exact Finset.max_abv_sum_one_le_of_isNonarchimedean (isNonarchimedean _ v.prop) _ x
      rwa [one_mul] at this

end HeightBounds7

section Helpers
variable [NumberField F]
open NumberField Height

private lemma ht_nonneg5 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_mul_le3 (x y : F) : StatementData.ht (x * y) ≤ StatementData.ht x + StatementData.ht y := by
  unfold StatementData.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma ht_pow3 (x : F) (n : ℕ) : StatementData.ht (x ^ n) = n * StatementData.ht x := by
  unfold StatementData.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma ht_sum_le_log_card_add_sum5 {α : Type*} (s : Finset α) (x : α → F) :
    StatementData.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, StatementData.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have slotDegree : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [slotDegree] at h
  unfold StatementData.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_nat_cast_le_self2 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma ht_root_le_of_monic_relation {N : ℕ} (hN : 1 ≤ N) (b : ℕ → F) {s : F}
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    StatementData.ht s ≤ Real.log N + ∑ l ∈ Finset.range N, StatementData.ht (b l) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have slotDegree : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hm := mul_height_root_le_of_pos_degree2 hN b h
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) ^ totalWeight F := pow_pos hNPos _
  have hProdBound : 0 < ∏ l ∈ Finset.range N, mulHeight₁ (b l) := Finset.prod_pos fun l _ => mulHeight₁_pos _
  have hl : logHeight₁ s ≤ (totalWeight F : ℝ) * Real.log N + ∑ l ∈ Finset.range N, logHeight₁ (b l) := by
    simp only [logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_pow, ← Real.log_prod (fun l _ => (mulHeight₁_pos _).ne'),
      ← Real.log_mul hpos.ne' hProdBound.ne']
    exact Real.log_le_log (mulHeight₁_pos _) hm
  rw [slotDegree] at hl
  unfold StatementData.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log N) (Module.finrank ℚ F : ℝ)]

private lemma source_hp_nonneg2 (P : BinaryPolynomial F) : 0 ≤ multivariateCoeffHeightSum P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg5 _

private lemma ht_eval_one_le_of_is_homogeneous {n N : ℕ} {P : BinaryPolynomial F} (hom : P.IsHomogeneous n) (hn : n ≤ N) (t : F) :
    StatementData.ht (MvPolynomial.eval ![1, t] P) ≤ ((N : ℝ) + 1) + multivariateCoeffHeightSum P + ((N : ℝ) + 1) * N * StatementData.ht t := by
  classical
  have hsum : ∀ m ∈ P.support, m 0 + m 1 = n := fun m hm => by
    have := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    exact this.symm
  have hcard : P.support.card ≤ N + 1 := by
    calc P.support.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card_of_injOn (fun m => m 1)
            (fun m hm => Finset.mem_coe.2 (Finset.mem_range.2 (by have := hsum m hm; dsimp only; omega)))
            (fun m hm m' hm' he => by
              have h1 := hsum m hm
              have h2 := hsum m' hm'
              have hM1Eq : m 1 = m' 1 := he
              exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, hM1Eq⟩))
      _ = N + 1 := Finset.card_range _
  have he : MvPolynomial.eval ![1, t] P = ∑ m ∈ P.support, P.coeff m * t ^ m 1 := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  have hScalarCondition := ht_nonneg5 t
  have hTermHt : ∀ m ∈ P.support,
      StatementData.ht (P.coeff m * t ^ m 1) ≤ StatementData.ht (P.coeff m) + N * StatementData.ht t := fun m hm => by
    refine (ht_mul_le3 _ _).trans ?_
    rw [ht_pow3]
    have hm1 : m 1 ≤ N := by
      have := hsum m hm
      omega
    have : (m 1 : ℝ) ≤ N := by exact_mod_cast hm1
    nlinarith
  rw [he]
  refine (ht_sum_le_log_card_add_sum5 P.support _).trans ?_
  have hc : (P.support.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have hNHtNonneg : 0 ≤ (N : ℝ) * StatementData.ht t := mul_nonneg (Nat.cast_nonneg _) hScalarCondition
  calc Real.log P.support.card + ∑ m ∈ P.support, StatementData.ht (P.coeff m * t ^ m 1)
      ≤ P.support.card + ∑ m ∈ P.support, (StatementData.ht (P.coeff m) + N * StatementData.ht t) :=
        add_le_add (log_nat_cast_le_self2 _) (Finset.sum_le_sum hTermHt)
    _ = P.support.card + multivariateCoeffHeightSum P + P.support.card * (N * StatementData.ht t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [multivariateCoeffHeightSum]
        ring
    _ ≤ ((N : ℝ) + 1) + multivariateCoeffHeightSum P + ((N : ℝ) + 1) * N * StatementData.ht t := by
        nlinarith

end Helpers

theorem ht_affine_root_le [NumberField F] {N : ℕ} {G : (BinaryPolynomial F)[X]} (hF : WeightedMonicForm 1 N G) {s t : F} (h : value2 G 1 s t = 0) :
    StatementData.ht s ≤ nestedCoeffHeightSum G + (N + 1) ^ 3 * StatementData.ht t + (N + 1) ^ 2 := by
  classical
  have hc : G.coeff N = 1 := by
    have := hF.monic.coeff_natDegree
    rwa [hF.deg] at this
  have hMinPoly : s ^ N + ∑ l ∈ Finset.range N, MvPolynomial.eval ![1, t] (G.coeff l) * s ^ l = 0 := by
    have h' := h
    simp only [value2] at h'
    rw [Polynomial.eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hc, map_one, one_mul] at h'
    rw [add_comm]
    exact h'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hMinPoly
    · exact h0
  have h1 := ht_root_le_of_monic_relation hN (fun l => MvPolynomial.eval ![1, t] (G.coeff l)) hMinPoly
  have hCoeffHt : ∀ l ∈ Finset.range N, StatementData.ht (MvPolynomial.eval ![1, t] (G.coeff l)) ≤
      ((N : ℝ) + 1) + multivariateCoeffHeightSum (G.coeff l) + ((N : ℝ) + 1) * N * StatementData.ht t := fun l hl =>
    ht_eval_one_le_of_is_homogeneous (hF.hom l (Finset.mem_range.1 hl).le) (by omega) t
  have hSumEq := Finset.sum_le_sum hCoeffHt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul] at hSumEq
  have hSourceLe : ∑ l ∈ Finset.range N, multivariateCoeffHeightSum (G.coeff l) ≤ nestedCoeffHeightSum G := by
    have hFilterSum : ∑ l ∈ (Finset.range N).filter (· ∈ G.support), multivariateCoeffHeightSum (G.coeff l) =
        ∑ l ∈ Finset.range N, multivariateCoeffHeightSum (G.coeff l) :=
      Finset.sum_filter_of_ne fun l _ hNonzero => by
        by_contra hl
        rw [Polynomial.notMem_support_iff.1 hl] at hNonzero
        exact hNonzero (by simp [multivariateCoeffHeightSum])
    rw [← hFilterSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
      fun l _ _ => source_hp_nonneg2 _
  have hAux := log_nat_cast_le_self2 N
  have hScalarCondition := ht_nonneg5 t
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCubeBound : (N : ℝ) * (((N : ℝ) + 1) * N * StatementData.ht t) ≤ ((N : ℝ) + 1) ^ 3 * StatementData.ht t := by
    have hk : (N : ℝ) * (((N : ℝ) + 1) * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right hk hScalarCondition
    linarith
  have hconst : Real.log N + (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  linarith

end ArithmeticCore.ControlledApproximation.heights
