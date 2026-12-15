/- Reading edition
Constructs arithmetic data valid for a frame configuration such that, at places matching a
given pair, integrality of U forces integrality of every selected stack element.
-/

module
public import P.Arithmetic.F.FinitePlaceCoverCoefficientBounds
public import P.Arithmetic.U.UniformChartPairArithmeticData
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.C.ChartReductionAndLocalLatticeEquality
public import P.Arithmetic.C.ChartFrameRealizationEvaluations
public import P.Arithmetic.H.HeightControlledEquationTraceTables

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

theorem ReducedBasisFamily.exists_selective_stack_data (V : ReducedBasisFamily hT s d Ω) {b : ChartBranchData s V.coefficientRing}
    (hb : ∀ o, (V.C o).CompatibleBranchData (V.f o) (b.filtrationRingMap (V.value2 o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : RationalEquationData V.coefficientRing, ∀ o, (P.filtrationRingMap (V.value2 o)).Valid2 (b.filtrationRingMap
        (V.value2 o)) A B s.coverExponent ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.value2 o b.U) ≤ 1 →
        ∀ z ∈ (P.filtrationRingMap (V.value2 o)).selectiveStack (b.filtrationRingMap (V.value2 o)) A s.coverExponent,
            FinitePlace.mk l z ≤ 1 := by
  have key : ∀ o, MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) ((V.C o).normalizedConstantCoeff2 A B) ∧
      IsCoprime ((V.C o).normalizedConstantCoeff2 A B) ((V.C o).additional_joint_input_proof A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).selected_pair_has_good_reduction (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).closure2), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.exists_uniform_pair_arithmetic_data A B (fun o => (key o).1) (fun o => (key o).2)
  refine ⟨P, fun o => ⟨ChartFrameData.IsCoverCertificate.valid_of_compatible_branch_data (hP o) (hb o) (key o).1,
      fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).levelLattice l hl i.1.1 := fun i => by
    rw [← (V.C o).local_lattice_eq_unit_sublattice (V.admissible o) hl hT]
    exact FrameSystem.mem_unit_sublattice_iff.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).IsCoverCertificate ((V.C o).pair l).1 ((V.C o).pair l).2 (P.filtrationRingMap (V.value2 o)) := by
    rw [hp]
    exact hP o
  have hle := ChartFrameData.IsCoverCertificate.finite_place_le_one (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end ArithmeticCore.FrobeniusProjectiveFiltration
