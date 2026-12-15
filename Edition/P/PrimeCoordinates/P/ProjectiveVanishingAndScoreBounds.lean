/- Reading edition
Bounds projective vanishing orders by polynomial degree, derives constant-weight score
estimates for coprime pairs, and proves nonpositivity on two points.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores

variable {k : Type} [Field k]

@[simp] theorem targetPolynomial_infty (f g : k[X]) : targetPolynomial OnePoint.infty f g = f := rfl
@[simp] theorem targetPolynomial_coe (v : k) (f g : k[X]) : targetPolynomial (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem projectiveVanishingOrder_infty (D : ℕ) (q : k[X]) : projectiveVanishingOrder OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem projectiveVanishingOrder_coe (v : k) (D : ℕ) (q : k[X]) : projectiveVanishingOrder (v : OnePoint k) D q =
    rootMultiplicity v q := rfl

theorem natDegree_left_le_pairDegree (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _
theorem natDegree_right_le_pairDegree (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem natDegree_targetPolynomial_le (l : OnePoint k) (f g : k[X]) : (targetPolynomial l f g).natDegree ≤ pairDegree f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegree_left_le_pairDegree f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_right_le_pairDegree f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_left_le_pairDegree f g)

theorem sum_projectiveVanishingOrder_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, projectiveVanishingOrder v D q ≤ ∑ v ∈ insert OnePoint.infty S, projectiveVanishingOrder v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ hWitness => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero hWitness)
  have h₂ : ∑ v ∈ S, projectiveVanishingOrder v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, projectiveVanishingOrder_infty] at h₁
  have := card_roots' q
  omega

theorem projectiveVanishingOrder_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    projectiveVanishingOrder v D q ≤ D := by
  simpa using sum_projectiveVanishingOrder_le hq hD {v}

theorem rootMultiplicity_pow_of_ne_zero2 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem projectiveVanishingOrder_pow {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    projectiveVanishingOrder v (n * D) (q ^ n) = n * projectiveVanishingOrder v D q := by
  induction v using OnePoint.rec with
  | infty => rw [projectiveVanishingOrder_infty, projectiveVanishingOrder_infty, natDegree_pow, Nat.mul_sub]
  | coe v => exact rootMultiplicity_pow_of_ne_zero2 hq v n

theorem pairDegree_pow (f g : k[X]) (n : ℕ) : pairDegree (f ^ n) (g ^ n) = n * pairDegree f g := by
  rw [pairDegree, pairDegree, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem pairDegree_zero_of_target_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : targetPolynomial l f g = 0) :
    pairDegree f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [pairDegree, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [pairDegree]
    omega

theorem target_unique_of_eq_zero {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : targetPolynomial l f g = 0)
    (hl' : targetPolynomial l' f g = 0) : l = l' := by
  have hNotBothZero : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ hNotBothZero
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ hNotBothZero
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => hNotBothZero ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem localPairScore_of_target_ne_zero (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : targetPolynomial l f g ≠ 0) :
    localPairScore a b l f g = min (a : ℤ) (2 * projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g) -
        a) := ite_eq_right hl

theorem localPairScore_le_weight (a : ℕ) (b l : OnePoint k) (f g : k[X]) : localPairScore a b l f g ≤ a := by
  unfold localPairScore
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem diagonalScore_le_of_degree_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : pairDegree f g = 0) : diagonalPairScore (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, localPairScore a v v f g ≤ (if targetPolynomial v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with hWitness
    · linarith [localPairScore_le_weight a v v f g]
    · have := projectiveVanishingOrder_le hWitness (natDegree_targetPolynomial_le v f g) v
      rw [localPairScore_of_target_ne_zero a v v hWitness]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => targetPolynomial v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v hWitness w hw =>
      target_unique_of_eq_zero h (Finset.mem_filter.1 hWitness).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have hCardLe : ((N.filter fun v => targetPolynomial v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [diagonalPairScore, pairScore, id, hD]
  nlinarith

theorem diagonalScore_eq_of_degree_ne_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    diagonalPairScore (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) - a) - 2 * pairDegree f g := by
  simp only [diagonalPairScore, pairScore, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => localPairScore_of_target_ne_zero a v v fun e => hD (pairDegree_zero_of_target_zero h e)

theorem target_order_le_pairDegree {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) (v : OnePoint k) :
    projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) ≤ pairDegree f g :=
  projectiveVanishingOrder_le (fun e => hD (pairDegree_zero_of_target_zero h e)) (natDegree_targetPolynomial_le v f g) v

theorem diagonalScore_le_degree_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    diagonalPairScore (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * pairDegree f g - a) - 2 * pairDegree f g := by
  rw [diagonalScore_eq_of_degree_ne_zero a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := target_order_le_pairDegree h hD v
  omega

theorem diagonalScore_nonpos_of_card_two (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : diagonalPairScore (fun _ => a) N f g ≤ 0 := by
  by_cases hD : pairDegree f g = 0
  · simpa [h2] using diagonalScore_le_of_degree_zero a N h hD
  · have := diagonalScore_le_degree_bound a N h hD
    rw [h2] at this
    omega

end AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores
