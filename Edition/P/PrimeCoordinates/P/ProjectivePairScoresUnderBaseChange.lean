/- Reading edition
Shows that field embeddings preserve projective vanishing orders and jet constraints, then
transports maximizing polynomial pairs through base change and projective coordinate
transformations.
-/

module

public import P.PrimeCoordinates.P.PairScoreMaximizers
public import P.PrimeCoordinates.P.PairScoreMobiusInvariance

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveSupportFibers
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem targetPolynomial_map (l : OnePoint k) (x y : k[X]) : targetPolynomial (l.map φ) (x.map φ) (y.map φ) =
    (targetPolynomial l x y).map φ := by
  cases l <;> simp [targetPolynomial]

theorem projectiveVanishingOrder_map (b : OnePoint k) (D : ℕ) (q : k[X]) : projectiveVanishingOrder (b.map φ) D
    (q.map φ) = projectiveVanishingOrder b D q := by
  cases b
  · simp [projectiveVanishingOrder]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem satisfiesJetConstraints_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h :
    SatisfiesJetConstraints n N b l D x y) :
    SatisfiesJetConstraints n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v hV => ?_⟩
  simpa only [targetPolynomial_map, projectiveVanishingOrder_map, Polynomial.map_eq_zero] using h.2.2 v hV

theorem finiteVanishingProduct_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    finiteVanishingProduct n N (fun v => (b v).map φ) = (finiteVanishingProduct n N b).map φ := by
  rw [finiteVanishingProduct, finiteVanishingProduct, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem pairScore_le_max_after_baseChange {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaximizingPair (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    pairScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ diagonalPairScore (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := exists_jet_pair_det n N id id (Set.injOn_id _)
  have up : pairScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have importedHeightGapProof := pairScore_dichotomy (Option.map_injective φ.injective).injOn hG
        (satisfiesJetConstraints_map φ s) (satisfiesJetConstraints_map φ s')
      ((by simp [← hd] : _ = (finiteVanishingProduct n N id).map φ).trans (finiteVanishingProduct_map φ n N id).symm) h'
    by_cases growthLabelVertex : f' * y.map φ = g' * x.map φ
    · exact (importedHeightGapProof.1 growthLabelVertex).le
    · exact (importedHeightGapProof.2 growthLabelVertex).trans (by omega)
  obtain ⟨f₀, g₀, hPairSpec, nonneg⟩ := exists_maximizing_nonneg (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ hPairSpec.1
  have importedHeightGapProof := pairScore_dichotomy (Set.injOn_id _) hG s s' hd h.1
  rw [← diagonalPairScore] at importedHeightGapProof
  by_cases growthLabelVertex : f * y = g * x
  · exact up.trans (importedHeightGapProof.1 growthLabelVertex).ge
  · have := importedHeightGapProof.2 growthLabelVertex
    omega

theorem pairScore_reindex_equivFin (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    pairScore (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = pairScore a N b l f g := by
  rw [pairScore, pairScore, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem exists_affine_chart_for_finite_field [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem exists_maximizing_pair_in_chart {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaximizingPair (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      pairScore (fun v => 2 * n v) N b (fun v => v.map φ) F G = diagonalPairScore (fun v => 2 * n v) N f g ∧
      (∀ s, projectivePairEval F G (b s) = (projectivePairEval f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        pairScore (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ diagonalPairScore (fun v => 2 * n v) N f g := by
  obtain ⟨co, importedHeightGapProof, val⟩ := pairScore_mobius_points γ (fun v => 2 * n v) N b (fun v =>
      v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨hMapSpec, val'⟩ := pairScore_map_field φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [importedHeightGapProof, hb]
    exact hMapSpec
  · obtain ⟨hInverseMapSpec, back, -⟩ := pairScore_mobius_points γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact pairScore_le_max_after_baseChange φ h hInverseMapSpec

end AuxiliaryTheory.PrimeCoordinates.ProjectiveSupportFibers
