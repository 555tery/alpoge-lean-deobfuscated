/- Reading edition
Constructs a substitution that isolates a chosen factor variable, controls weight growth
and expresses the two-variable embedding through local jets and a relation correction.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

open MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials

noncomputable section
namespace ArithmeticCore.AbcCriteria

private def coordinateSubstitutionPolys (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (PointIndex r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem coordinate_substitution_total_degree_le (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (coordinateSubstitutionPolys r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : PointIndex r, (X x : MvPolynomial (PointIndex r) ℤ).totalDegree ≤ r ^ 2 + 1 := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ idx15 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (PointIndex r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem coordinate_substitution_spec : CoordinateSubstitutionSpec := by
  intro p _ K _ r m v e
  set U := wittVariables p (fun _ : PointIndex r => m + 1) K
  set z : CoordinateFamily p (Fin 3) (CoordPolynomial K fun _ : PointIndex r => m + 1) := fun l => aeval U (coordinateSubstitutionPolys r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [ev_X]
    simp [hz, coordinateSubstitutionPolys, U, wittVariables, parameterCoord]
  · intro γ Q _ hQ
    have hzI : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PointIndex r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PointIndex r => m + 1) K (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (genericWitt_degreeBound Finset.univ i m).of_eq2 (by simp)
      have h := FiltrationTransfer.hasWittDegreeBound_aeval SevenSlotEmbedding.filtration_mono zero_le_one hu (coordinate_substitution_total_degree_le r v e l)
      simpa using h
    have := SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) P
    have hTruncMap : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (constantDepth 3 (m + 1)) z : CoordPolynomial K (constantDepth 3 (m + 1)) →+* _) (wittVariables p (constantDepth 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => truncate_map_ev_genericWitt (K := K) (dep := constantDepth 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (PointIndex r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (PointIndex r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (PointIndex r) ℤ) ^ ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (evaluatedWittTriple p K r m v) =
        WittVector.truncate (m + 1) (aeval U (tripleForm r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, coordinateSubstitutionPolys]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, CoordinateFamily.map, localJetTuple]
    fin_cases v <;> fin_cases i <;> simp [AuxiliaryTheory.CoordinateModels.sig] <;> simp only [hTruncMap, h0] <;> simp_all [tripleForm]

end ArithmeticCore.AbcCriteria
