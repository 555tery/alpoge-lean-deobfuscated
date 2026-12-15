/- Reading edition
Proves compactness of the unit slice, identifies tangent vectors with a Jacobian kernel
and shows that tangent frames span every tangent vector.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialGradientAndEulerIdentity
import P.Hyperbolicity.C.ConeTangentEquationsAndRank
import P.Hyperbolicity.H.HomogeneousConeGenerators
import P.Hyperbolicity.A.AnalyticConeChartsWithPrescribedFrame
import P.Hyperbolicity.L.LocalConeChartCoverage

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma isCompact_cone_unit_slice (C : Cone N n) : IsCompact {y ∈ C.periodPoints2 | normSq2 y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hSphereSetEq : {y ∈ C.periodPoints2 | normSq2 y = 1} =
        {y | normSq2 y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.periodPoints2, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [normSq2] at h1
    rw [hSphereSetEq]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold normSq2
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : ComplexVec N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ normSq2 y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma tangent_iff_mem_jacobian_ker (C : Cone N n) (y V : ComplexVec N) :
    C.IsTangent2 y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => evalGradient (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma smul_mem_period_points_and_tangent (C : Cone N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.periodPoints2 ∧ ∀ V, C.IsTangent2 y V → C.IsTangent2 (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [PolynomialGradientEuler.eval_smul_of_is_homogeneous17 he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [PolynomialGradientEuler.gradient_smul_of_isHomogeneous he, smul_dotProduct, hV j, smul_zero]

private lemma radial_vector_tangent (C : Cone N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) : C.IsTangent2 y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [PolynomialGradientEuler.gradient_dot_self_eq_degree_mul_eval he, hy.2 j, mul_zero]

private lemma exists_frame_cons_self (C : Cone N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ∃ V : Fin n → ComplexVec N, C.IsFrame2 y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => evalGradient (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (tangent_iff_mem_jacobian_ker C y y).1 (radial_vector_tangent C hy)
  have hfin : Module.finrank ℂ T = n + 1 := ConeTangentRank.finrank_ker_jacobian C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, hWitness, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hWitness (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, hWitness, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : ComplexVec N), hy, fun a => ?_, ?_⟩
  · refine (tangent_iff_mem_jacobian_ker C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : ComplexVec N) : Fin (n + 1) → ComplexVec N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact hWitness.map' T.subtype T.ker_subtype

private lemma tangent_mem_span_frame (C : Cone N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (B : Fin (n + 1) → ComplexVec N)
    (hB : C.IsFrame2 y B) (V : ComplexVec N) (hV : C.IsTangent2 y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => evalGradient (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (tangent_iff_mem_jacobian_ker C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, ConeTangentRank.finrank_ker_jacobian C hy])
  rw [heq]
  exact (tangent_iff_mem_jacobian_ker C y V).1 hV

theorem cone_idempotence_input : ConeGeometry3 := by
  intro N n C
  refine ⟨isCompact_cone_unit_slice C, HomogeneousConeGenerators.exists_homogeneous_cone_generators C, fun y hy =>
    ⟨smul_mem_period_points_and_tangent C hy, exists_frame_cons_self C hy, fun B hB V hV => tangent_mem_span_frame C hy B hB V hV,
      fun V hV => AnalyticConeCharts.exists_analytic_chart_with_frame C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact FiniteModelReduction.eventually_exists_smul_chart C χ t₀ hχ hF

end ArithmeticCore.Hyperbolic2
