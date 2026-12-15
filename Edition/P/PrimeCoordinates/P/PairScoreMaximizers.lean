/- Reading edition
Constructs polynomial pairs satisfying jet constraints with prescribed determinant,
derives a dichotomy for pair scores, and shows positive diagonal scores force proportional
pairs and a unique projective evaluation.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores
import P.PrimeCoordinates.P.PolynomialPairDefectsAndDegreeBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section Split
variable {k : Type} [Field k] {ι : Type}
theorem exists_jet_pair_det (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ SatisfiesJetConstraints n N b l (∑ v ∈ N, n v - G) x y ∧
      SatisfiesJetConstraints n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = finiteVanishingProduct n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ProjectiveInterpolation.exists_pair_det_eq_vanishingProduct
      (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, ProjectiveInterpolation.iff_coefficientSpace_double.2 ?_,
      ProjectiveInterpolation.iff_coefficientSpace_double.2 ?_,
    hd.trans (ProjectiveInterpolation.vanishingProduct_double_eq n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem pairScore_dichotomy {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : SatisfiesJetConstraints n N b l (∑ v ∈ N, n v - G) x y)
    (h' : SatisfiesJetConstraints n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = finiteVanishingProduct n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → pairScore (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → pairScore (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [ProjectiveInterpolation.iff_coefficientSpace_double] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have hCrossDiffNeZero : x * y' - y * x' ≠ 0 := by
    rw [hd, ← ProjectiveInterpolation.vanishingProduct_double_eq]
    exact ProjectiveInterpolation.vanishingProduct_ne_zero _ N b
  rw [ProjectiveInterpolation.pair_score_eq_sum_sub_twice_defect]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := ProjectiveInterpolation.pairDefect_eq_of_complementary_degrees hb h h' (by omega) hCrossDiffNeZero hfg e
    omega
  · have := ProjectiveInterpolation.sum_le_defect_add_degree_of_det_ne hb h e
    omega
private theorem exists_diagonal_score_dichotomy {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → diagonalPairScore a N f g = 2 * G) ∧ (f * y ≠ g * x → diagonalPairScore a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_jet_pair_det n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => pairScore_dichotomy (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← ProjectiveInterpolation.vanishingProduct_double_eq] at hd
  exact ProjectiveInterpolation.vanishingProduct_ne_zero _ _ _ hd.symm
theorem exists_maximizing_nonneg (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsMaximizingPair a N f g ∧ 0 ≤ diagonalPairScore a N f g := by
  obtain ⟨G, x, y, -, importedHeightGapProof⟩ := exists_diagonal_score_dichotomy ha N
  obtain ⟨f, g, hfg, e⟩ := ProjectiveInterpolation.exists_model_for_weighted_support x y
  have hG := (importedHeightGapProof f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (importedHeightGapProof f' g' h').1 e']
  · have := (importedHeightGapProof f' g' h').2 e'
    omega
theorem proportional_of_positive_scores {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < diagonalPairScore a N f g) (hp' : 0 < diagonalPairScore a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, importedHeightGapProof⟩ := exists_diagonal_score_dichotomy ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < diagonalPairScore a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (importedHeightGapProof f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem projectivePairEval_eq_of_proportional {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    projectivePairEval f g = projectivePairEval f' g' := by
  obtain ⟨c, rfl, rfl⟩ := ProjectiveInterpolation.exists_multiple_of_coprime_cross_eq h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (ProjectiveInterpolation.projectivePairEval_const_mul hu.ne_zero f g).symm
theorem abs_diagonal_score_sub_le (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |diagonalPairScore a N f g - diagonalPairScore a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [diagonalPairScore, diagonalPairScore, pairScore, pairScore, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ =>
      ProjectiveInterpolation.local_score_weight_lipschitz _ _ _ _ f g)
end Split

end AuxiliaryTheory.PrimeCoordinates
