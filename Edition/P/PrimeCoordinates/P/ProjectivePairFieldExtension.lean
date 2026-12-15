/- Reading edition
Shows that field embeddings preserve pair degree, projective vanishing order and local
scores, and commute with target polynomials and projective pair evaluation.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem pair_degree_map (f g : k[X]) : pairDegree (f.map φ) (g.map φ) = pairDegree f g := by
  simp [pairDegree]

theorem targetPolynomial_map (l : OnePoint k) (f g : k[X]) : targetPolynomial (l.map φ) (f.map φ) (g.map φ) =
    (targetPolynomial l f g).map φ := by
  cases l <;> simp [targetPolynomial]

theorem projectiveVanishingOrder_map (b : OnePoint k) (D : ℕ) (q : k[X]) : projectiveVanishingOrder (b.map φ) D
    (q.map φ) = projectiveVanishingOrder b D q := by
  cases b
  · simp [projectiveVanishingOrder]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem local_pair_score_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    localPairScore a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = localPairScore a b l f g := by
  by_cases h₀ : targetPolynomial l f g = 0 <;> simp [localPairScore, pair_degree_map, targetPolynomial_map,
      projectiveVanishingOrder_map, h₀]

theorem ratio_map (x y : k) : ratio_const_of_sq_eq (φ x) (φ y) = (ratio_const_of_sq_eq x y).map φ := by
  by_cases hx : x = 0 <;> simp [ratio_const_of_sq_eq, hx]

theorem projective_pair_eval_map (f g : k[X]) (s : OnePoint k) :
    projectivePairEval (f.map φ) (g.map φ) (s.map φ) = (projectivePairEval f g s).map φ := by
  cases s <;> simp [projectivePairEval, pair_degree_map, ratio_map]

end AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs
