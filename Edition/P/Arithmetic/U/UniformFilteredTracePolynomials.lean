/- Reading edition
Combines Witt evaluation filtration estimates with valid scaled chart tables to represent
traces of frame monomials by polynomials with uniform linear filtration bounds.
-/

module
public import P.Arithmetic.C.ChartBranchRealizationAndFrameValues
public import P.Arithmetic.S.ScaledTablesAndLineClassDescent
public import P.Arithmetic.W.WittRealizationEvaluationFiltration
public import P.Arithmetic.F.FilteredMonomialTraceReduction

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {φ A : Type} [CommRing A]

def wittWeightedFiltration (p : ℕ) [Fact p.Prime] (Z : Set A) : Difference.AlgebraFiltration (PrimeCoordinates.PrimeFieldClosure p) (RealizationFunctionRing p A) where
  level := weightedLevel p Z
  mono _ _ h := weighted_level_mono subset_rfl h
  one_mem := one_mem_weighted_level_zero
  mul_mem := mul_mem_weighted_level

private lemma lift_mem_wittFiltration_one {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    residueEvaluation p a ∈ (wittEvaluationFiltration p Z).F 1 0 := by
  have h := (mem_wittEvaluationFiltration_iff (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using liftToZero_mem_evaluatedFiltration (p := p) ha)
  simpa using h

private lemma map_mem_filtered_polynomials {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (hDataZ : ∀ e, q.coeff e ∈ Z) :
    q.map (residueEvaluation p) ∈ ((wittEvaluationFiltration p Z).Estimates6 1).F a 0 := by
  refine ((wittEvaluationFiltration p Z).Estimates6 1).mono (by push_cast; omega) le_rfl
    ((wittEvaluationFiltration p Z).mem_of_degree_and_coeff_bounds 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact lift_mem_wittFiltration_one (hDataZ e)

private lemma mem_weighted_polynomials_of_filtered {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (RealizationFunctionRing p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((wittEvaluationFiltration p Z).Estimates6 1).F n 0) : Q ∈ Difference.polynomialLevel (wittWeightedFiltration p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (wittEvaluationFiltration p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, mem_wittEvaluationFiltration_iff] at h
  have h' : Q.coeff j ∈ weightedLevel p Z (n - j) := by simpa using h
  exact h'

theorem ScaledChartTables.Valid2.exists_uniform_filtered_trace_poly [Finite φ] {b : ChartBranchData s A} {t : ScaledChartTables s φ A}
    {c : LineSelection s φ} (hb : b.Valid2) (ht : t.Valid2 c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : ExtendedBasisIndex s.σ.g → ℕ,
      ∃ Q ∈ Difference.polynomialLevel (wittWeightedFiltration p (t.selectiveStack c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : WittPoint p A) (C : RectangleRealization (b.filtrationRingMap x.residueMap8).core),
          Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮(b.filtrationRingMap x.residueMap8).lineParameter2 C η⟯ C.K
              (∏ i, (b.filtrationRingMap x.residueMap8).extendedFrameValues C ((t.filtrationRingMap x.residueMap8).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) ((b.filtrationRingMap x.residueMap8).lineParameter2 C η))
              (Q.map (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.LineIndex × ExtendedBasisIndex s.σ.g × Fin s.traceExponentCount =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.LineIndex × (ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have hDataZ : (t.table f η).constraintCoeffs ⊆ t.selectiveStack c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have hSmooth := ht f η hη
  have hn := s.lineDegree_le_iterate η
  obtain ⟨Q, hQ, hIdealEq2⟩ := exists_filtered_monomial_trace ((wittEvaluationFiltration p (t.selectiveStack c b f)).Estimates6 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (residueEvaluation p)))
    (τ := fun γ => ((t.table f η).τ γ).map (residueEvaluation p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (hSmooth.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (hSmooth.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact map_mem_filtered_polynomials (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => hDataZ (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => map_mem_filtered_polynomials (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => hDataZ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((wittEvaluationFiltration p (t.selectiveStack c b f)).Estimates6 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((wittEvaluationFiltration p (t.selectiveStack c b f)).Estimates6 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, mem_weighted_polynomials_of_filtered hQ', fun x C => ?_⟩
  have hRealization : (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x).comp (residueEvaluation p) = x.residueMap8 :=
    RingHom.ext fun _ => rfl
  have hb' : (b.filtrationRingMap x.residueMap8).Valid2 := ChartBranchData.Valid2.map (f := x.residueMap8) hb
  have hh := ChartBranchData.Valid2.grade_exposed_of_table_compatible (C := C) hb' (ht.map hb x.residueMap8 f η hη)
  refine hIdealEq2 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, hRealization]
    exact hh.eqn c'
  · rw [Polynomial.map_map, hRealization]
    exact hh.trace γ

end ArithmeticCore.FrobeniusProjectiveFiltration
