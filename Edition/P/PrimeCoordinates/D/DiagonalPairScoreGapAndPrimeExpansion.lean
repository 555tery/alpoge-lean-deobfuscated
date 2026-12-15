/- Reading edition
Establishes a score gap and weight perturbation bound for even weights, then shows that
prime expansion preserves maximizing pairs and their projective evaluations.
-/

module

public import P.PrimeCoordinates.P.PairScoreMaximizers

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DiagonalPairOptimization

section Homogenize2
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem two_mul_half_eq_of_even {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem exists_diagonal_score_gap (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → diagonalPairScore a N f g = 2 * G ∨ diagonalPairScore a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_jet_pair_det (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := pairScore_dichotomy (Set.injOn_id _) hG h h' hd hfg
  rw [two_mul_half_eq_of_even ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem maximizing_score_nonneg (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) : 0 ≤ diagonalPairScore a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := exists_maximizing_nonneg a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem maximizingPair_of_score_pos (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < diagonalPairScore a N f g) :
    IsMaximizingPair a N f g := by
  obtain ⟨G, hG⟩ := exists_diagonal_score_gap ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem eval_eq_or_score_le_neg_max (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) (h' : IsCoprime f' g') :
    projectivePairEval f g = projectivePairEval f' g' ∨ diagonalPairScore a N f' g' ≤ -diagonalPairScore a N f g := by
  obtain ⟨G, hG⟩ := exists_diagonal_score_gap ha N
  have h0 := maximizing_score_nonneg ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < diagonalPairScore a N f' g'
  · exact Or.inl (projectivePairEval_eq_of_proportional h.1 h' (proportional_of_positive_scores ha h.1 h' (by omega) hp))
  · right
    omega

theorem eval_eq_of_positive_score (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) (h' : IsCoprime f' g')
    (hp : 0 < diagonalPairScore a N f' g') : projectivePairEval f g = projectivePairEval f' g' := by
  have h0 := maximizing_score_nonneg ha h
  exact (eval_eq_or_score_le_neg_max ha h h').resolve_right (by omega)

def maxDiagonalScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ diagonalPairScore a N f g = x}

theorem maxDiagonalScore_eq_of_maximizing (h : IsMaximizingPair a N f g) : maxDiagonalScore a N = diagonalPairScore a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem maxDiagonalScore_diff_le {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |maxDiagonalScore a N - maxDiagonalScore a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_maximizing_nonneg a ha N
  obtain ⟨f', g', h', -⟩ := exists_maximizing_nonneg a' ha' N
  have h1 := abs_le.1 (abs_diagonal_score_sub_le a a' N f g)
  have h2 := abs_le.1 (abs_diagonal_score_sub_le a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [maxDiagonalScore_eq_of_maximizing h, maxDiagonalScore_eq_of_maximizing h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem diagonalPairScore_le_sum_weights (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    diagonalPairScore a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, localPairScore (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold localPairScore
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold diagonalPairScore pairScore
  omega
end Homogenize2

section Expand
variable {k : Type} [Field k]

theorem pairDegree_expand (q : ℕ) (f g : k[X]) : pairDegree (expand k q f) (expand k q g) = q * pairDegree f g := by
  simp only [pairDegree, natDegree_expand, mul_comm _ q, mul_max]

theorem targetPolynomial_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetPolynomial l (expand k q f) (expand k q g) = expand k q (targetPolynomial l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [targetPolynomial]

theorem rootMultiplicity_pow_of_ne_zero (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem projectiveVanishingOrder_expand_prime (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    projectiveVanishingOrder b (p * D) (expand _ p q) = p * projectiveVanishingOrder b D q := by
  induction b using OnePoint.rec with
  | infty => simp [projectiveVanishingOrder, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, rootMultiplicity_pow_of_ne_zero v q (Fact.out : p.Prime).ne_zero]

theorem localPairScore_expand_prime (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    localPairScore (p * a) b l (expand _ p f) (expand _ p g) = p * localPairScore a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold localPairScore
  rw [targetPolynomial_expand, pairDegree_expand, projectiveVanishingOrder_expand_prime]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem diagonalPairScore_expand_prime (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    diagonalPairScore (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * diagonalPairScore a N f g := by
  simp only [diagonalPairScore, pairScore, localPairScore_expand_prime, pairDegree_expand, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem projectivePairEval_expand_prime (f g : (ZMod p)[X]) : projectivePairEval (expand _ p f) (expand _ p g) =
    projectivePairEval f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectivePairEval, pairDegree_expand, coeff_expand_mul' hp]
  | coe v => simp [projectivePairEval, expand_eval, ZMod.pow_card]

theorem jetConstraints_expand_prime {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : SatisfiesJetConstraints n N b l D x y) :
    SatisfiesJetConstraints (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v hVCondition => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [targetPolynomial_expand, projectiveVanishingOrder_expand_prime]
    rcases h v hVCondition with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem finiteVanishingProduct_mul_prime {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    finiteVanishingProduct (fun v => p * n v) N b = expand _ p (finiteVanishingProduct n N b) := by
  rw [ZMod.expand_card, finiteVanishingProduct, finiteVanishingProduct, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem maximizingPair_expand_prime {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsMaximizingPair a N f g) : IsMaximizingPair (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (maximizing_score_nonneg ha h).lt_or_eq with h0 | h0
  · refine maximizingPair_of_score_pos (fun v => (ha v).mul_left p) hfg ?_
    rw [diagonalPairScore_expand_prime]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [diagonalPairScore_expand_prime, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_jet_pair_det (fun v => a v / 2) N id id (Set.injOn_id _)
  have hGZero : G = 0 := by
    have key := pairScore_dichotomy (Set.injOn_id _) hG hs hs' hd h.1
    rw [two_mul_half_eq_of_even ha] at key
    unfold diagonalPairScore at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst hGZero
  have he := jetConstraints_expand_prime hs
  have hSumAtS := jetConstraints_expand_prime hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he hSumAtS
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      finiteVanishingProduct (fun v => p * (a v / 2)) N id := by
    rw [finiteVanishingProduct_mul_prime, ← hd, map_sub, map_mul, map_mul]
  have key := pairScore_dichotomy (G := 0) (Set.injOn_id _) (Nat.zero_le _) he hSumAtS hd' h'
  have hDoubleHalfMul : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [hDoubleHalfMul] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end AuxiliaryTheory.PrimeCoordinates.DiagonalPairOptimization
