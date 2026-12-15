/- Reading edition
Proves degree bounds for compositions, decomposes scaled evaluations into homogeneous
components, and constructs a bounded-degree polynomial detecting common zeros of
homogeneous families via a Macaulay-type degree bound.
-/

import Mathlib
import P.Consequences.Z.ZeroLocusHomogeneousPowerBound

namespace ArithmeticCore.CutOutDegree
open MvPolynomial

variable {L ι κ : Type} [Field L]

theorem total_degree_aeval_le_mul3 {F τ : Type} [CommSemiring F] [Algebra F L] (p : MvPolynomial τ F)
    (f : τ → MvPolynomial ι L) {g : ℕ} (hf : ∀ i, (f i).totalDegree ≤ g) :
    (aeval f p).totalDegree ≤ p.totalDegree * g := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (f i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * g :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ p.totalDegree * g := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (le_totalDegree hs)

theorem eval_aeval6 {F τ : Type} [CommSemiring F] [Algebra F L] (p : MvPolynomial τ F) (f : τ → MvPolynomial ι L)
    (y : ι → L) : eval y (aeval f p) = aeval (fun i => eval y (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem eval_smul_of_is_homogeneous10 {p : MvPolynomial ι L} {d : ℕ} (hp : p.IsHomogeneous d) (t : L) (y : ι → L) :
    eval (t • y) p = t ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.1 hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem eval_smul_eq_sum_homogeneous2 (p : MvPolynomial ι L) (t : L) (y : ι → L) :
    eval (t • y) p = ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * eval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_congr rfl fun d _ => eval_smul_of_is_homogeneous10 (homogeneousComponent_isHomogeneous d p) t y

theorem homogeneousComponent_eval_eq_zero [Infinite L] {p : MvPolynomial ι L} {y : ι → L}
    (h : ∀ t : L, t ≠ 0 → eval (t • y) p = 0) (d : ℕ) : eval y (homogeneousComponent d p) = 0 := by
  by_cases hd : p.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd, map_zero]
  have zero : (∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.monomial e (eval y (homogeneousComponent e p))) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : L)).infinite_compl.mono fun t ht => ?_)
    have := h t ht
    rw [eval_smul_eq_sum_homogeneous2] at this
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← this]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · d) zero
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hd] using this

theorem exists_homogeneous_equations_of_cone [Infinite L] {Z : Set (ι → L)} {e : ℕ} (cone : ∀ z ∈ Z, ∀ t : L, t ≠ 0 → t • z ∈ Z)
    (sep : ∀ a, a ≠ 0 → a ∉ Z → ∃ p : MvPolynomial ι L, p.totalDegree ≤ e ∧ eval a p ≠ 0 ∧ ∀ z ∈ Z, eval z p = 0) :
    ∃ (μ : Type) (τ : μ → MvPolynomial ι L), (∀ i, ∃ d, (τ i).IsHomogeneous d) ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
      ∀ y, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ y ∈ Z) := by
  refine ⟨{p : MvPolynomial ι L // (∃ d, p.IsHomogeneous d) ∧ p.totalDegree ≤ e ∧ ∀ z ∈ Z, eval z p = 0},
    Subtype.val, fun i => i.2.1, fun i => i.2.2.1, fun y hy => ⟨fun h => ?_, fun h i => i.2.2.2 y h⟩⟩
  by_contra out
  obtain ⟨p, deg, ne, zero⟩ := sep y hy out
  refine ne ?_
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun d hd => h ⟨homogeneousComponent d p, ⟨d, homogeneousComponent_isHomogeneous d p⟩,
    ?_, fun z hz => homogeneousComponent_eval_eq_zero (fun t ht => zero _ (cone z hz t ht)) d⟩
  exact (homogeneousComponent_isHomogeneous d p).totalDegree_le.trans
    ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans deg)

def eliminationDegree (n m : ℕ) : ℕ := (n * (n * m + 1) ^ n + 1) ^ n

variable [CharZero L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] [Fintype κ]

theorem exists_homogeneous_sum_eq_monomial (f : κ → MvPolynomial ι L) {m : ℕ} (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (h0 : ∀ y : ι → L, (∀ k, eval y (f k) = 0) → y = 0) {d : ℕ}
    (hd : d + m = Fintype.card ι * (Fintype.card ι * m + 1) ^ Fintype.card ι) (s : ι →₀ ℕ) (hs : ∑ b, s b = d + m) :
    ∃ q : κ → MvPolynomial ι L, (∀ k, (q k).IsHomogeneous d) ∧ ∑ k, q k * f k = monomial s 1 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, (Fintype.card ι * m + 1) ^ Fintype.card ι ≤ s b := by
    by_contra h
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b (_ : b ∈ Finset.univ) =>
      not_le.1 (not_exists.1 h b)
    rw [hs, hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact lt_irrefl _ this
  obtain ⟨N, -, hN, mem⟩ := ArithmeticResults.LogCotangent2.CoefficientHeightEstimate.exists_X_pow_mem_span_of_only_zero
      f hm hf (fun x hx => by
    have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := AlgebraicClosure L)
    choose y hy using fun i => bij.2 (x i)
    have hxy : x = algebraMap L _ ∘ y := funext fun i => (hy i).symm
    have : y = 0 := h0 y fun k => bij.1 (by
      have := hx k
      rw [hxy, aeval_algebraMap_apply] at this
      simpa using this)
    rw [hxy, this]
    exact funext fun i => map_zero _) b
  have mem' : (monomial s 1 : MvPolynomial ι L) ∈ Ideal.span (Set.range f) := by
    have : (monomial s 1 : MvPolynomial ι L) = monomial (s - Finsupp.single b N) 1 * X b ^ N := by
      rw [X_pow_eq_monomial, monomial_mul_monomial,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (hN.trans hb)), mul_one]
    rw [this]
    exact Ideal.mul_mem_left _ _ mem
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 mem'
  refine ⟨fun k => homogeneousComponent d (c k), fun k => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hom : (monomial s 1 : MvPolynomial ι L).IsHomogeneous (d + m) :=
    isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum, hs])
  have self : homogeneousComponent (d + m) (monomial s 1 : MvPolynomial ι L) = monomial s 1 := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hom), ite_eq_left rfl]
  rw [← self, ← hc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← sum_homogeneousComponent (c k), Finset.sum_mul, map_sum]
  have hSumEstimate4 (e : ℕ) : homogeneousComponent (d + m) (homogeneousComponent e (c k) * f k) =
      if e = d then homogeneousComponent d (c k) * f k else 0 := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous e (c k)).mul (hf k)))]
    by_cases h : e = d
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  simp only [hSumEstimate4, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

variable {μ : Type} [Fintype μ]

theorem exists_elimination_poly_homogeneous (f : κ → μ → MvPolynomial ι L) {m : ℕ} (hm : 1 ≤ m)
    (hf : ∀ k l, (f k l).IsHomogeneous m) (a₀ : μ → L)
    (h0 : ∀ y : ι → L, (∀ k, eval y (∑ l, a₀ l • f k l) = 0) → y = 0) :
    ∃ p : MvPolynomial μ L, p.totalDegree ≤ eliminationDegree (Fintype.card ι) m ∧ eval a₀ p ≠ 0 ∧
      ∀ (a : μ → L) (y : ι → L), y ≠ 0 → (∀ k, eval y (∑ l, a l • f k l) = 0) → eval a p = 0 := by
  classical
  have hom (a : μ → L) (k : κ) : (∑ l, a l • f k l).IsHomogeneous m :=
    (mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hf k l)))
  obtain ⟨d, hd⟩ : ∃ d, d + m = Fintype.card ι * (Fintype.card ι * m + 1) ^ Fintype.card ι := by
    have pos : 0 < Fintype.card ι := Fintype.card_pos
    refine ⟨_, Nat.sub_add_cancel ?_⟩
    calc m ≤ Fintype.card ι * m + 1 := (Nat.le_mul_of_pos_left m pos).trans (Nat.le_succ _)
      _ ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι := Nat.le_self_pow pos.ne' _
      _ ≤ _ := Nat.le_mul_of_pos_left _ pos
  let S : Finset (ι →₀ ℕ) := Finset.univ.finsuppAntidiag (d + m)
  have hS (s : ι →₀ ℕ) : s ∈ S ↔ ∑ b, s b = d + m := by simp [S, Finset.mem_finsuppAntidiag]
  choose q hq sum using fun s : S => exists_homogeneous_sum_eq_monomial _ hm (hom a₀) h0 hd s.1 ((hS _).1 s.2)
  let M : Matrix S S (MvPolynomial μ L) := Matrix.of fun s t => ∑ l, (∑ k, q s k * f k l).coeff t.1 • X l
  have value (a : μ → L) (s t : S) : eval a (M s t) = (∑ k, q s k * ∑ l, a l • f k l).coeff t.1 := by
    simp only [M, Matrix.of_apply, map_sum, smul_eval, eval_X, Finset.mul_sum, mul_smul_comm, coeff_sum, coeff_smul,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨M.det, ?_, ?_, fun a y hy zero => ?_⟩
  · have card : Fintype.card S ≤ eliminationDegree (Fintype.card ι) m := by
      have le (s : S) (b : ι) : s.1 b < d + m + 1 := Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans ((hS _).1 s.2).le)
      have := Fintype.card_le_of_injective (fun (s : S) (b : ι) => (⟨s.1 b, le s b⟩ : Fin (d + m + 1)))
        fun s t h => Subtype.ext (Finsupp.ext fun b => congrArg Fin.val (congrFun h b))
      rwa [Fintype.card_fun, Fintype.card_fin, hd] at this
    have entry (s t : S) : (M s t).totalDegree ≤ 1 :=
      totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X l).le
    rw [Matrix.det_apply]
    refine totalDegree_finsetSum_le fun π _ => ?_
    rw [Units.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (le_trans ?_ card))
    simpa using Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => entry (π t) t
  · have : (eval a₀).mapMatrix M = 1 := by
      ext s t
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, value, sum, coeff_monomial, Matrix.one_apply]
      simp only [Subtype.ext_iff]
    rw [RingHom.map_det, this, Matrix.det_one]
    exact one_ne_zero
  · rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    refine ⟨fun t => ∏ i, y i ^ t.1 i, fun h => ?_, funext fun s => ?_⟩
    · have := congrFun h ⟨Finsupp.single b (d + m), (hS _).2 (by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_single])⟩
      simp only [Pi.zero_apply, Finset.prod_eq_zero_iff, Finsupp.single_apply] at this
      obtain ⟨i, -, hi⟩ := this
      split_ifs at hi with e
      · exact hb (e ▸ (pow_eq_zero_iff (by omega)).1 hi)
      · simp at hi
    · have hHomogeneous10 : (∑ k, q s k * ∑ l, a l • f k l).IsHomogeneous (d + m) :=
        IsHomogeneous.sum _ _ _ fun k _ => (hq s k).mul (hom a k)
      have pull_zero_eq_one : eval y (∑ k, q s k * ∑ l, a l • f k l) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun k _ => by rw [map_mul, zero k, mul_zero]
      rw [eval_eq'] at pull_zero_eq_one
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, value, Pi.zero_apply]
      rw [Finset.sum_coe_sort S fun t => (∑ k, q s k * ∑ l, a l • f k l).coeff t * ∏ i, y i ^ t i, ← pull_zero_eq_one]
      refine (Finset.sum_subset (fun t ht => (hS t).2 ?_) fun t _ ht => ?_).symm
      · rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hHomogeneous10 (mem_support_iff.1 ht)
      · rw [notMem_support_iff.1 ht, zero_mul]

theorem exists_bounded_degree_cone_eliminant (f : κ → μ → MvPolynomial ι L) {g : ℕ} (hf : ∀ k l, (f k l).totalDegree ≤ g) (a₀ : μ → L)
    (h0 : ∀ y : ι → L, (∀ k, eval y (∑ l, a₀ l • f k l) = 0) → y = 0) :
    ∃ p : MvPolynomial μ L, p.totalDegree ≤ eliminationDegree (Fintype.card ι) (g + 1) ∧ eval a₀ p ≠ 0 ∧
      ∀ (a : μ → L) (y : ι → L), y ≠ 0 → (∀ t : L, t ≠ 0 → ∀ k, eval (t • y) (∑ l, a l • f k l) = 0) →
        eval a p = 0 := by
  let f' : κ × Fin (g + 1) × ι → μ → MvPolynomial ι L := fun k l =>
    X k.2.2 ^ (g + 1 - k.2.1) * homogeneousComponent k.2.1 (f k.1 l)
  have sum (a : μ → L) (k : κ × Fin (g + 1) × ι) :
      ∑ l, a l • f' k l = X k.2.2 ^ (g + 1 - k.2.1) * homogeneousComponent k.2.1 (∑ l, a l • f k.1 l) := by
    simp only [f', map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  obtain ⟨p, deg, ne, zero⟩ := exists_elimination_poly_homogeneous f' (m := g + 1) (Nat.le_add_left 1 g) (fun k l => by
    have := (isHomogeneous_X_pow (R := L) k.2.2 (g + 1 - k.2.1)).mul
      (homogeneousComponent_isHomogeneous k.2.1 (f k.1 l))
    rwa [Nat.sub_add_cancel k.2.1.2.le] at this) a₀ (fun y hy => by
    by_contra ne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ne
    refine ne (h0 y fun k => ?_)
    have deg : (∑ l, a₀ l • f k l).totalDegree ≤ g :=
      totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (hf k l)
    rw [← sum_homogeneousComponent (∑ l, a₀ l • f k l), map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have := hy (k, ⟨e, (Finset.mem_range.1 he).trans_le (Nat.succ_le_succ deg)⟩, b)
    rw [sum, map_mul, map_pow, eval_X] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hb))
  refine ⟨p, deg, ne, fun a y hy h => zero a y hy fun k => ?_⟩
  rw [sum, map_mul, homogeneousComponent_eval_eq_zero fun t ht => h t ht k.1, mul_zero]

theorem eliminationDegree_mul_le {r g : ℕ} (hr : r ≤ g) :
    eliminationDegree (r + 1) (g + 1) * (g + 2) ≤ (g + 2) ^ (2 * (g + 2) ^ 2) := by
  have pos : 0 < g + 2 := Nat.succ_pos _
  have h₁ : (r + 1) * (g + 1) + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h₂ : ((r + 1) * (g + 1) + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * (g + 1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h₃ : (r + 1) * ((r + 1) * (g + 1) + 1) ^ (r + 1) + 1 ≤ (g + 2) ^ (2 * (g + 1) + 1) := by
    have one : 1 ≤ (g + 2) ^ (2 * (g + 1)) := Nat.one_le_pow _ _ pos
    have := Nat.mul_le_mul (Nat.succ_le_succ hr) h₂
    rw [pow_succ (g + 2) (2 * (g + 1))]
    simp only [Nat.succ_eq_add_one] at this
    nlinarith
  have h₄ : eliminationDegree (r + 1) (g + 1) ≤ (g + 2) ^ ((2 * (g + 1) + 1) * (g + 1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h₃ _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  refine (Nat.mul_le_mul_right _ h₄).trans ?_
  rw [← pow_succ]
  exact Nat.pow_le_pow_right pos (by nlinarith)

end ArithmeticCore.CutOutDegree
