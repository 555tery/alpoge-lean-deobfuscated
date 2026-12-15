/- Reading edition
Studies linearly correlated Gaussian pairs, computing quadrant probabilities, difference
laws, squared and hinge integrals, and proves a measure is identified by quadrant limits
together with weak convergence.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMarginals
public import P.Auxiliary.B.BivariateMomentGeneratingFunctions
public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory

private theorem exists_continuous_quadrant_approx (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ (∀ z, |f z| ≤ 1) ∧
    ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ], μ.real (Ici a ×ˢ Ici b) ≤ ∫ z, f z ∂μ ∧
      ∫ z, f z ∂μ ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε)) := by
  obtain ⟨f, f₀, f₁, mem⟩ := exists_continuous_zero_one_of_isClosed (X := ℝ × ℝ)
    (s := (Ioi (a - ε) ×ˢ Ioi (b - ε))ᶜ) (t := Ici a ×ˢ Ici b) (isOpen_Ioi.prod isOpen_Ioi).isClosed_compl
    (isClosed_Ici.prod isClosed_Ici) (disjoint_compl_left_iff_subset.2 (prod_mono
      (Ici_subset_Ioi.2 (by linarith)) (Ici_subset_Ioi.2 (by linarith))))
  have bound : ∀ z, |f z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(mem z).1], (mem z).2⟩
  refine ⟨f, f.continuous, bound, fun μ _ => ?_⟩
  have int : Integrable f μ := (integrable_const 1).mono' f.continuous.aestronglyMeasurable (ae_of_all _ bound)
  have hMeasurableIciProd : ∀ a b : ℝ, MeasurableSet (Ici a ×ˢ Ici b) := fun _ _ => measurableSet_Ici.prod measurableSet_Ici
  constructor
  · rw [← integral_indicator_one (hMeasurableIciProd _ _)]
    refine integral_mono ((integrable_const 1).indicator (hMeasurableIciProd _ _)) int fun z => ?_
    by_cases hz : z ∈ Ici a ×ˢ Ici b
    · rw [indicator_of_mem hz, f₁ hz]
    · rw [indicator_of_notMem hz]; exact (mem z).1
  · rw [← integral_indicator_one (hMeasurableIciProd _ _)]
    refine integral_mono int ((integrable_const 1).indicator (hMeasurableIciProd _ _)) fun z => ?_
    by_cases hz : z ∈ Ici (a - ε) ×ˢ Ici (b - ε)
    · rw [indicator_of_mem hz]; exact (mem z).2
    · have out : z ∈ (Ioi (a - ε) ×ˢ Ioi (b - ε))ᶜ := fun h => hz (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self h)
      rw [indicator_of_notMem hz, f₀ out, Pi.zero_apply]

private theorem le_quadrant_of_le_shrunk (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {t a b : ℝ}
    (h : ∀ ε > 0, t ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε))) : t ≤ μ.real (Ici a ×ˢ Ici b) := by
  have hm : Measurable fun z : ℝ × ℝ => min (z.1 - a) (z.2 - b) := by fun_prop
  have read : ∀ c, (μ.map fun z : ℝ × ℝ => min (z.1 - a) (z.2 - b)).real (Ici c) =
      μ.real (Ici (a + c) ×ˢ Ici (b + c)) := fun c => by
    rw [map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext z
    simp only [mem_preimage, mem_Ici, le_min_iff, mem_prod, le_sub_iff_add_le']
  have := le_measure_ici_of_forall_lt (μ.map fun z : ℝ × ℝ => min (z.1 - a) (z.2 - b)) (t := t) (c := 0)
    fun c hc => by simpa only [read, sub_neg_eq_add] using h (-c) (neg_pos.2 hc)
  simpa only [read, add_zero] using this

theorem eq_of_quadrant_and_weak_limit {I : Type*} {l : Filter I} [l.NeBot] (μ : I → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] {ν γ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hν : ∀ a b, Tendsto (fun i => (μ i).real (Ici a ×ˢ Ici b)) l (𝓝 (ν.real (Ici a ×ˢ Ici b))))
    (hγ : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
      Tendsto (fun i => ∫ z, f z ∂μ i) l (𝓝 (∫ z, f z ∂γ))) : ν = γ := by
  refine Filtration2.measure_ext_Ici_prod_Ici fun a b => le_antisymm ?_ ?_
  · refine le_quadrant_of_le_shrunk γ fun ε hε => ?_
    obtain ⟨f, cont, bound, between⟩ := exists_continuous_quadrant_approx a b hε
    exact (le_of_tendsto_of_tendsto' (hν a b) (hγ f cont bound) fun i => (between (μ i)).1).trans (between γ).2
  · refine le_quadrant_of_le_shrunk ν fun ε hε => ?_
    obtain ⟨f, cont, bound, between⟩ := exists_continuous_quadrant_approx a b hε
    exact (between γ).1.trans (le_of_tendsto_of_tendsto' (hγ f cont bound) (hν _ _) fun i => (between (μ i)).2)

theorem integral_gaussianPair (p q r : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) : ∫ z, f z ∂gaussianPair p q r =
    ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [gaussianPair, integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem gaussianPair_quadrant (p q r a b : ℝ) : (gaussianPair p q r).real (Ici a ×ˢ Ici b) = gaussianQuadrant p q r a b := by
  rw [gaussianPair, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem map_gaussianPair_sub {p q r d : ℝ} (h : d ^ 2 = (p - q) ^ 2 + r ^ 2) :
    (gaussianPair p q r).map (fun z => z.1 - z.2) = (gaussianReal 0 1).map fun z => d * z := by
  have form : ∀ (t : ℝ) (z : ℝ × ℝ), t * (z.1 - z.2) = t * z.1 + -t * z.2 := fun t z => by ring
  refine map_eq_of_mgf_eq (by fun_prop) (by fun_prop)
    (fun t => by simpa only [form] using gaussian_pair_has_all_exp_moments p q r t (-t)) (funext fun t => ?_)
  have pair := bivariate_mgf_gaussian_pair p q r t (-t)
  simp only [mgf, form, ← mul_assoc]
  rw [integral_exp_mul_standard_gaussian, ← bivariateMgf, pair]
  congr 2
  linear_combination (-t ^ 2) * h

theorem integral_hinge_gaussianPair {p q r d : ℝ} (h : d ^ 2 = (p - q) ^ 2 + r ^ 2) (ϑ : ℝ) :
    ∫ z, max (z.1 - z.2 - ϑ) 0 ∂gaussianPair p q r = gaussianHinge d ϑ := by
  have := congrArg (fun m : Measure ℝ => ∫ t, max (t - ϑ) 0 ∂m) (map_gaussianPair_sub h)
  rwa [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at this

theorem integral_sq_sub_gaussianPair (p q r : ℝ) :
    ∫ z, (z.1 - z.2) ^ 2 ∂gaussianPair p q r = (p - q) ^ 2 + r ^ 2 := by
  have h : √((p - q) ^ 2 + r ^ 2) ^ 2 = (p - q) ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have := congrArg (fun m : Measure ℝ => ∫ t, t ^ 2 ∂m) (map_gaussianPair_sub h)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at this
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  simp only [this, mul_pow, integral_const_mul, h, second, mul_one]

theorem map_pi_weighted_sum_insert {J : Type} [Fintype J] [DecidableEq J] (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (w : J → ℝ) {s : Finset J} {c : J} (hc : c ∉ s) :
    (Measure.pi fun _ : J => μ).map (fun ω => ∑ k ∈ insert c s, w k • ω k) =
      ((μ.map fun z => w c • z).prod ((Measure.pi fun _ : J => μ).map fun ω => ∑ k ∈ s, w k • ω k)).map
        fun p => p.1 + p.2 := by
  have hWeightedCoordMeasurable : ∀ k, Measurable fun ω : J → ℝ × ℝ => w k • ω k := fun k => by fun_prop
  have ind : iIndepFun (fun k (ω : J → ℝ × ℝ) => w k • ω k) (Measure.pi fun _ : J => μ) :=
    iIndepFun_pi (X := fun k z => w k • z) fun k => by fun_prop
  have one : (Measure.pi fun _ : J => μ).map (fun ω => w c • ω c) = μ.map fun z => w c • z :=
    ((Measurable.measurePreserving (f := fun z : ℝ × ℝ => w c • z) (by fun_prop) μ).comp
      (measurePreserving_eval (fun _ : J => μ) c)).map_eq
  have hSumIndep := (ind.indepFun_finsetSum_of_notMem hWeightedCoordMeasurable hc).symm
  rw [Finset.sum_fn] at hSumIndep
  have conv := hSumIndep.map_add_eq_map_conv_map (hWeightedCoordMeasurable c) (Finset.measurable_sum _ fun k _ =>
      hWeightedCoordMeasurable k)
  rw [one] at conv
  simp only [Finset.sum_insert hc]
  exact conv

end AuxiliaryTheory
