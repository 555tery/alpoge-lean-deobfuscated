/- Reading edition
Proves multiplicative closure and submodule-product rules for bounded-weight Witt
coordinate polynomials and bounds the weights of bivariate evaluations, homogeneous
algebra homomorphisms, and Frobenius lifts.
-/

import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.W.WittAdditionPullbackVariables

noncomputable section

namespace ArithBounds.WittPolynomials

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem indexWeight_eq_sum_support (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem mem_weight_at_most_of_le {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) :
    Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem weight_at_most_mono3 {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weight_at_most_of_le hQ h

theorem one_mem_weight_at_most_zero : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem weightAtMost_mul_le (x y : ℝ) :
    weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

theorem prod_mem_weightAtMost {α : Type} (S : Finset α) (f : α → CoordPolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_mul_weightAtMost_of_le (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (h : x ≤ y) : P ∈ M * weightAtMost p dep K ω y :=
  mul_le_mul' le_rfl (weight_at_most_mono3 h) hP

theorem mem_mul_weightAtMost_zero (M : Submodule K (CoordPolynomial K dep)) {P : CoordPolynomial K dep} (hP : P ∈ M) :
    P ∈ M * weightAtMost p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP one_mem_weight_at_most_zero

theorem mul_mem_mul_weightAtMost_left (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) :
    P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightAtMost p dep K ω x * weightAtMost p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (weightAtMost_mul_le x y) h1

theorem mul_mem_mul_weightAtMost_right (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ weightAtMost p dep K ω x) (hQ : Q ∈ M * weightAtMost p dep K ω y) :
    P * Q ∈ M * weightAtMost p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact mul_mem_mul_weightAtMost_left M hQ hP

theorem mul_mem_mul_submodule_weightAtMost (A B : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) :
    P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightAtMost p dep K ω x * (B * weightAtMost p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (weightAtMost_mul_le x y) h1

theorem prod_mem_sup_mul_weightAtMost {α : Type} (M : Submodule K (CoordPolynomial K dep))
    (A : α → Submodule K (CoordPolynomial K dep)) (y : α → CoordPolynomial K dep) {a b c e β : ℝ} (hEAddALeBeta : e + a ≤ β)
    (hBLeBeta : b ≤ β) (hCLeBeta : c ≤ β) (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b)
    (hc : ∀ i, y i ∈ weightAtMost p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔
        M * weightAtMost p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 one_mem_weight_at_most_zero,
      Submodule.mem_sup_left (mem_mul_weightAtMost_zero 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) ihx).trans ((weightAtMost_mul_le _ _).trans (weight_at_most_mono3 ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hySum⟩ := Submodule.mem_sup.1 (hy j)
    have hx1Weight : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' ihx le_rfl).trans (weightAtMost_mul_le _ _) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hySum]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_submodule_weightAtMost _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost_left M hy2 hx1Weight)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hEAddALeBeta hn])
    · exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost_right M (hc j) hx2) (by push_cast; nlinarith)

private theorem aeval_monomial_fin_two (U : Fin 2 → CoordPolynomial K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem add_le_of_mem_support_totalDegree {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem pow_sub_pow_mem_mul_weight_at_most (M : Submodule K (CoordPolynomial K dep)) {e : ℝ} (he :
    0 ≤ e) {u u' : CoordPolynomial K dep}
    (hu : u ∈ weightAtMost p dep K ω e) (hu' : u' ∈ weightAtMost p dep K ω e) (hd : u - u' ∈ M * weightAtMost p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * weightAtMost p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weightAtMost p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le hu i)
        (pow_mem_weight_le hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using mul_mem_mul_weightAtMost_left M hd hs

theorem aeval_mem_weightAtMost_of_totalDegree {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → CoordPolynomial K dep)
    (hU : ∀ i, U i ∈ weightAtMost p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ weightAtMost p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin_two]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le (hU 0) _)
      (pow_mem_weight_le (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast add_le_of_mem_support_totalDegree hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem aeval_sub_aeval_mem_mul_weight_at_most (M : Submodule K (CoordPolynomial K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → CoordPolynomial K dep) (hU : ∀ i, U i ∈ weightAtMost p dep K ω e) (hU' : ∀ i, U' i ∈ weightAtMost p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weightAtMost p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * weightAtMost p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin_two, aeval_monomial_fin_two, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast add_le_of_mem_support_totalDegree hh hs
  refine add_mem (mem_mul_weightAtMost_of_le M (mul_mem_mul_weightAtMost_left M
      (pow_sub_pow_mem_mul_weight_at_most M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_weight_le (hU 1) _)) ?_)
    (mem_mul_weightAtMost_of_le M (mul_mem_mul_weightAtMost_right M (pow_mem_weight_le (hU' 0) _)
      (pow_sub_pow_mem_mul_weight_at_most M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem algHom_homogeneous_mem_weightAtMost {σ : Type} (φ : MvPolynomial σ K →ₐ[K] CoordPolynomial K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weightAtMost p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ weightAtMost p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hSupportSumEq : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← hSupportSumEq, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (prod_mem_weightAtMost _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_weight_le (hX i) _)

private theorem frobenius_lift_X_mem_weight_at_most_one {l : ι} (hl : 1 ≤ dep l) : wittFrobeniusSubstitution p dep K
    (X l) ∈ weightAtMost p dep K 1 1 := by
  rw [wittFrobeniusSubstitution, aeval_X, AdditionPullback.wittVariables_coeff hl, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, AdditionPullback.mkCoord, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem frobeniusLift_mem_weightAtMost2 (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 δ := by
  simpa using algHom_homogeneous_mem_weightAtMost (wittFrobeniusSubstitution p dep K) (fun l =>
      frobenius_lift_X_mem_weight_at_most_one (h0 l)) hf

end ArithBounds.WittPolynomials

end
