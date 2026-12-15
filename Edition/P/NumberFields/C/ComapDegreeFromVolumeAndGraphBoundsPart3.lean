/- Reading edition
Combines volume and graph degree estimates with vanishing of the top degree and local
defect summability to obtain a lower bound for the preimage degree.
-/

import P.NumberFields.A.ArithmeticSectionDegreeStatements

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates
    AuxiliaryTheory.LocalModels

namespace ComapDegreeLowerBound

variable (A : LocalExpansionData)

theorem equiv_matrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    equivMatrix A.F e * equivMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [equivMatrix, Ne.symm hk])
    (by simp)]
  simp [equivMatrix, Matrix.one_apply, eq_comm]

theorem map_top_equiv_matrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (equivMatrix A.F e) = ⊤ :=
  SubmoduleModel.Sub.map_top_of_rightInverse (equiv_matrix_mul_symm A e)

theorem deg_top_eq_of_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← map_top_equiv_matrix A e, A.dg.reindex e ⊤ (SubmoduleModel.Generated.top ι)]

theorem deg_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SubmoduleModel.Sub.prod_top_top, A.dg.blockSum _ _ (SubmoduleModel.Generated.top ι) (SubmoduleModel.Generated.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.deg_top
  rw [unit, add_zero]

theorem deg_top_fin (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_top_sum_unit, deg_top_eq_of_equiv A (Equiv.emptySum (Fin 0) Unit)]
    exact A.deg_top
  | succ n ih =>
    rw [← deg_top_eq_of_equiv A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      deg_top_sum_unit, ih]

theorem deg_top (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [deg_top_eq_of_equiv A (Fintype.equivFin ι), deg_top_fin]

theorem summable_log_mul_localDefect {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toEquivariantModel.Generated S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localMapDefect ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem nat_abs_graph_matrix_entry_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : matrixHeight t ≤ N) (k : κ) (j : ι ⊕ κ) : (SupportReduction.binomialRowFactor t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [SupportReduction.binomialRowFactor, Matrix.one_apply, h] using hN
    · simp [SupportReduction.binomialRowFactor, h]

end ComapDegreeLowerBound

open ComapDegreeLowerBound in
theorem comap_degree_bound_of_volume_graph (volume : MatrixMapDegreeBound) (graph : EvaluationGraphDegreeBound) :
    ComapDegreeLowerBound := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toEquivariantModel.Generated ((⊤ : A.M.Sub ι).blockSum Λ) := SubmoduleModel.Generated.blockSum
      (SubmoduleModel.Generated.top ι) hΛ
  have hVolume := volume A (SupportReduction.binomialRowFactor t) _ N hS (by omega) (nat_abs_graph_matrix_entry_le hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).blockSum Λ) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (SupportReduction.binomialRowFactor t)) ⊥ =
      SupportReduction.evalGraphClosure (intMatrixCast A.F t) Λ := by
    rw [SupportReduction.cast_graph_matrix]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).blockSum Λ) = A.dg.deg Λ := by
    rw [A.dg.blockSum _ _ (SubmoduleModel.Generated.top ι) hΛ, deg_top, zero_add]
  have rank : FiniteRankModel.size2 (((⊤ : A.M.Sub ι).blockSum Λ).map (intMatrixCast A.F
      (SupportReduction.binomialRowFactor t))) ≤ Fintype.card κ :=
    (FiniteRankModel.dim_mono le_top).trans_eq (by rw [FiniteRankModel.dim_top, A.mass2, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.localMapDefect ℓ (SupportReduction.binomialRowFactor t) ((⊤ : A.M.Sub ι).blockSum Λ)).toReal ≤
      A.B.tau2 (SupportReduction.binomialRowFactor t) ((⊤ : A.M.Sub ι).blockSum Λ) :=
    (summable_log_mul_localDefect A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : sizeLogCost (Fintype.card ι + Fintype.card κ) ≤ sizeLogCost (Fintype.card ι + 2 * Fintype.card κ) :=
      sizeLogCost_mono (by omega)
  rw [ker, split, sizes] at hVolume
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
