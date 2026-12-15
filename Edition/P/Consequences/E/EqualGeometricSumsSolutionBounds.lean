/- Reading edition
Combines natural abc and powerful polynomial value bounds to bound all four parameters of
equal geometric sums and deduce finiteness of solutions.
-/

module
public import P.Consequences.E.ExplicitEqualGeometricSumBounds
public import P.Consequences.E.EffectiveBoundsForPowerfulValues

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial StatementData

private lemma sum_range_three_pow (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma geometric_sum_bound_five_three :
    ∀ x y m n : ℕ, IsEqualGeometricSumSolution x y m n → n = 3 → m = 5 → x ≤ 5 ∧ y ≤ 5 ∧ m ≤ 5 ∧ n ≤ 5 := by
  intro x y m n hs hn hm
  subst hn hm
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  rw [sum_range_three_pow] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hsum
  have auxiliaryBlockCompatibility : (2 * y + 1) ^ 2 = 4 * x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 + 4 * x + 1 := by nlinarith
  have hx : x = 2 := by
    by_contra hx
    have hx3 : 3 ≤ x := by omega
    rcases le_or_gt (2 * y + 1) (2 * x ^ 2 + x) with h | h
    · have := Nat.mul_le_mul h h
      nlinarith
    · have h' : 2 * x ^ 2 + x + 1 ≤ 2 * y + 1 := h
      have := Nat.mul_le_mul h' h'
      nlinarith
  subst hx
  have : y ≤ 5 := by nlinarith
  omega

private def geometricSumCubic : ℤ[X] := C 4 * X ^ 3 + C 4 * X ^ 2 + C 4 * X + C 1

private lemma geometric_sum_cubic_root_count_ge : 3 ≤ simpleComplexRootCount geometricSumCubic := by
  classical
  set g := geometricSumCubic.map (Int.castRingHom ℂ) with hg'
  have hg : g = C 4 * X ^ 3 + C 4 * X ^ 2 + C 4 * X + C 1 := by
    simp only [hg', geometricSumCubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, map_ofNat, map_one, Polynomial.map_ofNat, Polynomial.map_one]
  have hdeg : g.natDegree = 3 := by rw [hg]; exact natDegree_cubic (by norm_num)
  have hg0 : g ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  have hMult : ∀ z : ℂ, g.rootMultiplicity z ≤ 1 := by
    intro z
    by_contra h
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hg0] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : g.eval z = 4 * z ^ 3 + 4 * z ^ 2 + 4 * z + 1 := by rw [hg]; simp
    have e2 : (derivative g).eval z = 12 * z ^ 2 + 8 * z + 4 := by
      rw [hg]; simp; ring
    rw [IsRoot.def, e1] at h1
    rw [IsRoot.def, e2] at h2
    have : (19 : ℂ) = 0 := by
      linear_combination (-48 * z - 17) * h1 + (16 * z ^ 2 + 11 * z + 9) * h2
    norm_num at this
  have hNodup2 : g.roots.Nodup :=
    Multiset.nodup_iff_count_le_one.2 fun z => by rw [count_roots]; exact hMult z
  have hLevelSet : {z : ℂ | g.rootMultiplicity z = 1} = (g.roots.toFinset : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0]
    constructor
    · intro h; exact (rootMultiplicity_pos hg0).1 (by omega)
    · intro h; have := (rootMultiplicity_pos hg0).2 h; have := hMult z; omega
  unfold simpleComplexRootCount
  rw [← hg', hLevelSet, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hNodup2,
    IsAlgClosed.card_roots_eq_natDegree, hdeg]

private lemma geometric_sum_cubic_nat_degree : geometricSumCubic.natDegree = 3 :=
  natDegree_cubic (by norm_num)

private lemma geometric_sum_cubic_coeff_bound (i : ℕ) : |geometricSumCubic.coeff i| ≤ ((4 : ℕ) : ℤ) := by
  simp only [geometricSumCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> subst_vars <;> simp_all

private lemma geometric_sum_bound_four_three {B : ℕ → ℕ → ℕ} (hB : PowerfulValueArgumentBound B) :
    ∀ x y m n : ℕ, IsEqualGeometricSumSolution x y m n → n = 3 → m = 4 →
      x ≤ B 3 4 ∧ y ≤ 1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 ∧ m ≤ 4 ∧ n ≤ 3 := by
  intro x y m n hs hn hm
  subst hn hm
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  rw [sum_range_three_pow] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hsum
  have heval : geometricSumCubic.eval (x : ℤ) = (2 * (y : ℤ) + 1) ^ 2 := by
    have : ((1 + x + x ^ 2 + x ^ 3 : ℕ) : ℤ) = ((1 + y + y ^ 2 : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    simp [geometricSumCubic]
    linear_combination 4 * this
  have hNonzero : geometricSumCubic.eval (x : ℤ) ≠ 0 := by rw [heval]; positivity
  have hPowBound8 : IsPowerful (geometricSumCubic.eval (x : ℤ)) := by
    rw [heval]
    intro p hp hdvd
    exact pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2
  have hb := hB geometricSumCubic geometric_sum_cubic_root_count_ge 4 geometric_sum_cubic_coeff_bound
    (x : ℤ) hNonzero hPowBound8
  rw [geometric_sum_cubic_nat_degree, abs_of_nonneg (by positivity)] at hb
  have hxB : x ≤ B 3 4 := by exact_mod_cast hb
  have hy : y ≤ 1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 := by
    have h2 : x ^ 2 ≤ B 3 4 ^ 2 := Nat.pow_le_pow_left hxB 2
    have h3 : x ^ 3 ≤ B 3 4 ^ 3 := Nat.pow_le_pow_left hxB 3
    nlinarith
  exact ⟨hxB, hy, le_rfl, le_rfl⟩

def GeometricSumSolutionBound (T : ℕ) : Prop :=
  ∀ x y m n : ℕ, IsEqualGeometricSumSolution x y m n → x ≤ T ∧ y ≤ T ∧ m ≤ T ∧ n ≤ T

def geometricSumBoundConst (K : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ :=
  max (equalGeometricSumBound K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)

theorem geometric_sum_solution_bound {K : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (hK : ∀ t : ℕ, AbcInequalityAt (1 / ((t : ℝ) + 1)) (K t))
    (hB : PowerfulValueArgumentBound B) : GeometricSumSolutionBound (geometricSumBoundConst K B) := by
  intro x y m n hs
  have hA := le_max_left (equalGeometricSumBound K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)
  have hS := le_max_right (equalGeometricSumBound K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)
  unfold geometricSumBoundConst
  have hn := hs.2.2.1
  have hnm := hs.2.2.2.1
  rcases Nat.lt_or_ge n 4 with hnLarge2 | hnLarge2
  · have hn3 : n = 3 := by omega
    rcases Nat.lt_or_ge m 6 with hmLarge | hmLarge
    · rcases (by omega : m = 4 ∨ m = 5) with hm | hm
      · have := geometric_sum_bound_four_three     hB x y m n hs hn3 hm; omega
      · have := geometric_sum_bound_five_three     x y m n hs hn3 hm; omega
    · have := equal_geometric_sum_parameters_le       hK hs (Or.inr ⟨hn3, hmLarge⟩); omega
  · have := equal_geometric_sum_parameters_le hK hs (Or.inl hnLarge2); omega

theorem finite_geometric_solutions_of_bound {T : ℕ} (h : GeometricSumSolutionBound T) : EqualGeometricSumSolutionsFinite := by
  refine ((Set.finite_Iic T).prod ((Set.finite_Iic T).prod ((Set.finite_Iic T).prod
    (Set.finite_Iic T)))).subset ?_
  rintro ⟨x, y, m, n⟩ hs
  simp only [Set.mem_prod, Set.mem_Iic]
  exact h x y m n hs

end ArithmeticResults
