/- Reading edition
Derives weight bounds for local jet and relation substitutions from Witt degree estimates
for their tuples and the degree bound on relation polynomials.
-/

import P.Abc.A.AuxiliaryPolynomialExports
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem relation_totalDegree (r : ℕ) (v : Fin 3) :
    (relationPoly r v).totalDegree ≤ r ^ 2 + 1 := by
  have hTripleFormDegree : (tripleForm r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [tripleForm, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have hVariableProduct : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (PointIndex r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (PointIndex r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (hTripleFormDegree.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem witt_variable_degree_bound {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K i) :=
  (genericWitt_degreeBound (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).of_eq2 (by simp)

private theorem local_jet_tuple_degree_bound (v : Fin 3) (e : ℕ) (l : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (localJetTuple p K m v e l) := by
  set z := wittVariables p (constantDepth 3 (m + 1)) K
  have hm := SevenSlotEmbedding.filtration_mono (p := p) (dep := constantDepth 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : WittAuxiliary.HasWittDegreeBound (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((witt_variable_degree_bound p K m 1).pow e).mul (witt_variable_degree_bound p K m 2)).of_eq2 (by push_cast; ring)
  have hB : WittAuxiliary.HasWittDegreeBound (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ)
      ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (witt_variable_degree_bound p K m 0).mono hm (by omega)
  have hC : WittAuxiliary.HasWittDegreeBound (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.neg2
  have hxo : localJetTuple p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem relation_witt_tuple_degree_bound (r : ℕ) (v : Fin 3) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PointIndex r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (evaluatedWittTriple p K r m v) :=
  (FiltrationTransfer.hasWittDegreeBound_aeval (SevenSlotEmbedding.filtration_mono) zero_le_one (witt_variable_degree_bound p K m)
      (relation_totalDegree r v)).of_eq2
    (by push_cast; ring)

end Prime

theorem substitution_weights : SubstitutionWeightBounds := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) (fun l => local_jet_tuple_degree_bound p K m v e l) hP
    simpa using h
  · have h := SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) (fun l => relation_witt_tuple_degree_bound p K m r l) hQ
    simpa using h

end ArithBounds.Abc.TwoStageMethod
