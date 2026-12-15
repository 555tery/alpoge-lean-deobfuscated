/- Reading edition
For valid scaled chart tables of bounded size, finds a degree bound such that traces of
products of extended frame values reduced modulo primes are given by fixed filtered
polynomials evaluated at line coordinates.
-/

module
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Arithmetic.U.UniformFilteredTracePolynomials
import all P.Arithmetic.U.UniformFilteredTracePolynomials

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.V.Vojta
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem ScaledChartTables.Valid2.exists_trace_polynomials {u : ChartBranchData s A} {t : ScaledChartTables s φ A} {c : LineSelection s φ}
    (hu : u.Valid2) (ht : t.Valid2 c u) (hIndexWeightEq : t.PolynomialSizeBound (trivialSize A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : ExtendedBasisIndex s.σ.g → ℕ,
      ∃ Q ∈ Difference.polynomialLevel (wittWeightedFiltration p (t.selectiveStack c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : WittPoint p A) (C : RectangleRealization (u.filtrationRingMap x.residueMap8).core),
          Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮(u.filtrationRingMap x.residueMap8).lineParameter2 C η⟯ C.K
              (∏ l, (u.filtrationRingMap x.residueMap8).extendedFrameValues C ((t.filtrationRingMap x.residueMap8).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) ((u.filtrationRingMap x.residueMap8).lineParameter2 C η))
              (Q.map (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (trivialSize_poly_eq_natDegree _).symm.trans_le (RingSize2.size_coeff_le_iterate (trivialSize A).doubleCoverPoly hG ((hIndexWeightEq.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((trivialSize_poly_eq_natDegree _).symm.trans_le ((hIndexWeightEq.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.val_add_le (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.add_one_le_iterate_succ (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have hDataZ : (t.table f η).constraintCoeffs ⊆ t.selectiveStack c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have hSmooth := ht f η hη
  have hn := s.lineDegree_le_iterate η
  obtain ⟨Q, hQ, hIdealEq2⟩ := exists_filtered_monomial_trace ((wittEvaluationFiltration p (t.selectiveStack c u f)).Estimates6 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (residueEvaluation p)))
    (τ := fun γ => ((t.table f η).τ γ).map (residueEvaluation p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (hSmooth.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (hSmooth.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact map_mem_filtered_polynomials (hB₁ f η c k) (by push_cast; omega)
        fun e => hDataZ (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => map_mem_filtered_polynomials (hB₂ f η γ) (by push_cast; omega)
      fun e => hDataZ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((wittEvaluationFiltration p (t.selectiveStack c u f)).Estimates6 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((wittEvaluationFiltration p (t.selectiveStack c u f)).Estimates6 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, mem_weighted_polynomials_of_filtered hQ', fun x C => ?_⟩
  have hRealization : (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x).comp (residueEvaluation p) = x.residueMap8 :=
    RingHom.ext fun _ => rfl
  have hu' : (u.filtrationRingMap x.residueMap8).Valid2 := ChartBranchData.Valid2.map (f := x.residueMap8) hu
  have hh := ChartBranchData.Valid2.grade_exposed_of_table_compatible (C := C) hu' (ht.map hu x.residueMap8 f η hη)
  refine hIdealEq2 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, hRealization]
    exact hh.eqn c'
  · rw [Polynomial.map_map, hRealization]
    exact hh.trace γ

end ArithmeticCore.FrobeniusProjectiveFiltration
