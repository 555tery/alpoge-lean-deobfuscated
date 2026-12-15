/- Reading edition
Defines homogenized Möbius substitution of polynomials and shows pair scores and
projective evaluations transform equivariantly under GL2 acting on points or labels, and
under field homomorphisms.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores
import P.PrimeCoordinates.P.ProjectivePolynomialCoordinateChanges
import P.PrimeCoordinates.P.ProjectivePairFieldExtension

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def homogenizedMobius (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1), C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem homogenizedMobius_eq_sub (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : homogenizedMobius γ D q =
    ProjectivePolynomialPairs.sub2 γ D q :=
  (ProjectivePolynomialPairs.triple_form_eq_fin_sum D q _ _).symm
theorem pairScore_mobius_points (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (homogenizedMobius γ (pairDegree f g) f) (homogenizedMobius γ (pairDegree f g) g) ∧
      pairScore a N b l (homogenizedMobius γ (pairDegree f g) f) (homogenizedMobius γ (pairDegree f g) g) =
          pairScore a N (fun v => γ • b v) l f g ∧
      ∀ s, projectivePairEval (homogenizedMobius γ (pairDegree f g) f) (homogenizedMobius γ (pairDegree f g) g) s =
          projectivePairEval f g (γ • s) := by
  simp only [homogenizedMobius_eq_sub]
  refine ⟨ProjectivePolynomialPairs.coprime_sub γ h, ?_, ProjectivePolynomialPairs.projective_pair_eval_sub γ h⟩
  simp only [pairScore, ProjectivePolynomialPairs.local_pair_score_sub γ _ _ _ h, ProjectivePolynomialPairs.pair_degree_sub γ h]
theorem pairScore_mobius_labels (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      pairScore a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) =
        pairScore a N b l f g ∧
      ∀ s, projectivePairEval (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • projectivePairEval f g s := by
  refine ⟨ProjectivePolynomialPairs.coprime_target_change γ h, ?_, ProjectivePolynomialPairs.projective_pair_eval_target_change γ h⟩
  simp only [pairScore, ProjectivePolynomialPairs.local_pair_score_target_change γ _ _ _ h,
      ProjectivePolynomialPairs.pair_degree_target_change γ h]
omit [DecidableEq k] in
theorem pairScore_map_field {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    (f g : k[X]) : pairScore a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) = pairScore a N b l f g ∧
      ∀ s, projectivePairEval (f.map φ) (g.map φ) (s.map φ) = (projectivePairEval f g s).map φ := by
  refine ⟨?_, ProjectivePolynomialPairs.projective_pair_eval_map φ f g⟩
  simp only [pairScore, ProjectivePolynomialPairs.local_pair_score_map, ProjectivePolynomialPairs.pair_degree_map]
end AuxiliaryTheory.PrimeCoordinates
