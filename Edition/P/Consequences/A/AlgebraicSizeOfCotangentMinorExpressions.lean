/- Reading edition
Bounds the algebraic sizes of specialized polynomial values, coordinate derivatives,
cotangent entries and powered minor ratios divided by normalized homogeneous evaluations.
-/

module
public import P.Consequences.A.AlgebraicSizeAndCoefficientBounds
public import P.Consequences.C.CotangentMinorNormsAndFrameBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta AlgebraicSize

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev ChartLift.independentCoordinates (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀) : IndependentParameterField :=
  ⟨uniformThetaSelfBound.Z.K, uniformThetaSelfBound.T, fun t => uniformThetaSelfBound.w t, uniformThetaSelfBound.indep⟩

variable (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀)

include uniformThetaSelfBound in
theorem ChartLift.base_coordinate_ne_zero : z o ≠ 0 := by
  intro h0
  have h1 : uniformThetaSelfBound.w (ChartVariable.coord2 o) = 1 := by rw [uniformThetaSelfBound.coordEq, uniformThetaSelfBound.xi_origin_eq_one]
  have h := uniformThetaSelfBound.spec (X (ChartVariable.coord2 o) - 1) (by simp [h1])
  simp [chartPoint, augmentedCoordinates2, ChartVariable.coord2, h0] at h

include uniformThetaSelfBound in
theorem ChartLift.normalized_specialisation_ne_zero (hs : (specialise2 θ qs).IsHomogeneous e)
    (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (specialise2 θ qs) ≠ 0 := by
  have h := hs.aeval_const_mul (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero uniformThetaSelfBound.base_coordinate_ne_zero)) hEvalNe50

theorem ChartLift.chart_section_ne_zero (hs : (specialise2 θ qs).IsHomogeneous e)
    (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    uniformThetaSelfBound.w (ChartVariable.sectionRatio b) ≠ 0 := by
  intro h0
  have h := uniformThetaSelfBound.spec (X (ChartVariable.sectionRatio b)) (by simp [h0])
  simp only [aeval_X, chartPoint, augmentedCoordinates2, ChartVariable.sectionRatio, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact uniformThetaSelfBound.normalized_specialisation_ne_zero hs hEvalNe50 h
  · exact h.elim ((hB b).mp b.2) uniformThetaSelfBound.base_coordinate_ne_zero

theorem ChartLift.alg_size_specialised_aeval (hGrowthAux3 : Size2.BoxEstimates G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g q) (hg : g ≤ G uniformThetaSelfBound.m) :
    AlgOfSize2 (G^[2] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ q)) := by
  have hWitness : ∀ o' : Option (Fin (r + 1)),
      AlgOfSize2 (G uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (o'.elim (uniformThetaSelfBound.w ChartVariable.doubleLowerThreshold) uniformThetaSelfBound.Z.ξ) := by
    rintro (_ | l)
    · exact uniformThetaSelfBound.size _
    · rw [Option.elim_some, ← uniformThetaSelfBound.coordEq]
      exact uniformThetaSelfBound.size _
  refine (hGrowthAux3.independence uniformThetaSelfBound.independentCoordinates _ _).1 _ _ hWitness
    ⟨q, 1, Bounded2.mono hg hq, bounded_one _, by simp, ?_⟩
  rw [map_one, one_mul, aeval_specialise_option, uniformThetaSelfBound.thresholdEq]

theorem ChartLift.graded_parameter_derivatives (hG : Good G) (hr : r + 1 ≤ uniformThetaSelfBound.m) (i : Fin uniformThetaSelfBound.Z.n) :
    uniformThetaSelfBound.independentCoordinates.StructuralData (G uniformThetaSelfBound.m) fun t => uniformThetaSelfBound.Z.D i (uniformThetaSelfBound.independentCoordinates.y t) := by
  have hm : r + 1 ≤ G uniformThetaSelfBound.m := hr.trans (hG.lowerTail _).le
  have hT : Fintype.card uniformThetaSelfBound.T ≤ G uniformThetaSelfBound.m := (Nat.le_succ_of_le uniformThetaSelfBound.card_free_le_r).trans hm
  refine ⟨hT, hT, fun t =>
    AlgOfSize2.mono ((Nat.le_add_left 2 uniformThetaSelfBound.m).trans (hG.add_two_le_growth _))
      (alg_of_size_of_eq_zero_or_one _ ?_)⟩
  have h := uniformThetaSelfBound.dual i (uniformThetaSelfBound.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change uniformThetaSelfBound.Z.D i (uniformThetaSelfBound.w t) = 0 ∨ uniformThetaSelfBound.Z.D i (uniformThetaSelfBound.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem ChartLift.alg_size_variable_derivative (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) (hr : r + 1 ≤ uniformThetaSelfBound.m)
    (i : Fin uniformThetaSelfBound.Z.n) (j : ChartVariable r B) :
    AlgOfSize2 (G^[2] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (uniformThetaSelfBound.Z.D i (uniformThetaSelfBound.w j)) :=
  hGrowthAux3.derivation_size_bound uniformThetaSelfBound.independentCoordinates _ (uniformThetaSelfBound.Z.D i) _ (uniformThetaSelfBound.graded_parameter_derivatives hG hr i) (uniformThetaSelfBound.size j)

theorem ChartLift.alg_size_cotangent_entry (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) (hr : r + 1 ≤ uniformThetaSelfBound.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G uniformThetaSelfBound.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin uniformThetaSelfBound.Z.n) : AlgOfSize2 (G^[3] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (cotangentRows uniformThetaSelfBound.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → uniformThetaSelfBound.Z.K :=
    Sum.elim (fun l => aeval uniformThetaSelfBound.Z.ξ (ω.c a uniformThetaSelfBound.Z.o l)) fun l => uniformThetaSelfBound.Z.D i (uniformThetaSelfBound.Z.ξ l)
  have hu : ∀ j, AlgOfSize2 (G^[2] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a uniformThetaSelfBound.Z.o l
      simpa [u, ← hq'] using uniformThetaSelfBound.alg_size_specialised_aeval hGrowthAux3 hq hg
    · simpa [u, ← uniformThetaSelfBound.coordEq] using uniformThetaSelfBound.alg_size_variable_derivative hG hGrowthAux3 hr i (ChartVariable.coord2 l)
  have hb : r + 1 + 2 ≤ G^[2] uniformThetaSelfBound.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.add_two_le_growth _).trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl))
  refine (hGrowthAux3.independence uniformThetaSelfBound.independentCoordinates _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    Bounded2.mono (by simpa using hb) (bounded_sum_mul_vars Finset.univ _ _), bounded_one _,
    by simp, ?_⟩
  simp [u, cotangentRows, NormalizedFunctionField.tripleForm]

theorem ChartLift.log_derivative_eq_chart_quotient (b : B) (j : Fin uniformThetaSelfBound.Z.n) :
    uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b j =
      uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.sectionRatio b)) / uniformThetaSelfBound.w (ChartVariable.sectionRatio b) := by
  have h : aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs) / uniformThetaSelfBound.Z.ξ b ^ e = uniformThetaSelfBound.w (ChartVariable.sectionRatio b) := by
    rw [← uniformThetaSelfBound.section_mul_coord_pow_eq b, mul_div_cancel_right₀ _ (pow_ne_zero _ (uniformThetaSelfBound.xi_ne_zero b))]
  simp only [NormalizedFunctionField.chartLogDifferential2, h, Pi.smul_apply, smul_eq_mul, NormalizedFunctionField.derivationVector]
  rw [inv_mul_eq_div]

open Classical in
theorem ChartLift.alg_size_of_mem_chart_family (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) (hr : r + 1 ≤ uniformThetaSelfBound.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G uniformThetaSelfBound.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : uniformThetaSelfBound.Z.K}
    (hf : f ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b) :
    AlgOfSize2 (G^[4] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y f := by
  have hW := uniformThetaSelfBound.alg_size_cotangent_entry hG hGrowthAux3 hr hg hc
  have hn : Fintype.card (Fin uniformThetaSelfBound.Z.n) ≤ G^[3] uniformThetaSelfBound.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le uniformThetaSelfBound.derivation_rank_le).trans (hr.trans (hG.le_growth_iterate 3 _))
  have h1 : 1 ≤ G^[2] uniformThetaSelfBound.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 2 _))
  have hdl : ∀ j, AlgOfSize2 (G^[3] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y
      (uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b j) := by
    intro j
    rw [uniformThetaSelfBound.log_derivative_eq_chart_quotient b j]
    exact alg_of_size_div2 hGrowthAux3 _ h1 (uniformThetaSelfBound.alg_size_variable_derivative hG hGrowthAux3 hr j _)
      (AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (uniformThetaSelfBound.size _))
      (uniformThetaSelfBound.chart_section_ne_zero hs hEvalNe50 hB b)
  rw [NormalizedFunctionField.chartMinors, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (hGrowthAux3.independence _ _ (Fin uniformThetaSelfBound.Z.n)).2 _ hn fun i j => hW _ _
  · refine (hGrowthAux3.independence _ _ (Fin uniformThetaSelfBound.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem ChartLift.alg_size_minor_ratio_pow_div_section (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) (hr : r + 1 ≤ uniformThetaSelfBound.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G uniformThetaSelfBound.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : uniformThetaSelfBound.Z.K}
    (hf₀ : f₀ ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b)
    (hfNe14 : f₀ ≠ 0) (I : Fin uniformThetaSelfBound.Z.n → Fin ω.g) :
    AlgOfSize2 (G^[7] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y
      ((uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I / f₀) ^ (G^[6] uniformThetaSelfBound.m) / uniformThetaSelfBound.w (ChartVariable.sectionRatio b)) := by
  have h1 : 1 ≤ G^[4] uniformThetaSelfBound.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
  have hs0 := uniformThetaSelfBound.chart_section_ne_zero hs hEvalNe50 hB b
  have hx : AlgOfSize2 (G^[5] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I / f₀) :=
    alg_of_size_div2 hGrowthAux3 _ h1 (uniformThetaSelfBound.alg_size_of_mem_chart_family hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (uniformThetaSelfBound.alg_size_of_mem_chart_family hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b hf₀) hfNe14
  have hFiveLeSix : G^[5] uniformThetaSelfBound.m ≤ G^[6] uniformThetaSelfBound.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hSixteenLe : G uniformThetaSelfBound.m ≤ G^[6] uniformThetaSelfBound.m := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  refine (hGrowthAux3.independence uniformThetaSelfBound.independentCoordinates (G^[6] uniformThetaSelfBound.m) (Fin 2)).1
    ![uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I / f₀, uniformThetaSelfBound.w (ChartVariable.sectionRatio b)] _
    (fun j => by fin_cases j; exacts [AlgOfSize2.mono hFiveLeSix hx, AlgOfSize2.mono hSixteenLe (uniformThetaSelfBound.size _)])
    ⟨X 0 ^ G^[6] uniformThetaSelfBound.m, X 1, bounded_X_pow _ _,
      Bounded2.mono (h1.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)) (bounded_X _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end Vojta

end ArithmeticResults.GeneratedCotangent2
