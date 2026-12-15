/- Reading edition
Bounds dot products and shows that vectors close to a dual system stay linearly
independent. Uses this to keep frames along small perturbations of discs and assembles a
perturbation estimate.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.C.CircleMeanBoundFromLeviForm
import P.Hyperbolicity.U.UniformTripleFormVariation
import P.Hyperbolicity.U.UniformDiscVariationEstimates
import P.Hyperbolicity.I.InterchangeOfCircleAverages
import P.Hyperbolicity.C.CircleIntegrabilityOfParameterAverages

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep
open ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.WeightedDiscVariationBoundStep

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

private theorem norm_dot_product_le_dim_mul_norm_mul_norm2 {P : ℕ} (u v : ComplexVec P) : ‖u ⬝ᵥ v‖ ≤ P * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u i * v i‖ ≤ ∑ _i : Fin P, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = P * (‖u‖ * ‖v‖) := by simp

private theorem linearIndependent_of_close_to_dual {m P : ℕ} (l w v : Fin m → ComplexVec P) (A ε : ℝ)
    (hl : ∀ a, ‖l a‖ ≤ A) (hDual : ∀ a b, l a ⬝ᵥ w b = if a = b then 1 else 0)
    (hWitness : ∀ b, ‖w b - v b‖ ≤ ε) (hA : 0 ≤ A) (hSmallPert : m * (P * (A * ε)) ≤ 1 / 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hAux : ∀ a, g a = ∑ b, g b * (l a ⬝ᵥ (w b - v b)) := by
    intro a
    have h1 : l a ⬝ᵥ (∑ b, g b • v b) = 0 := by rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simp only [dotProduct_smul, smul_eq_mul] at h1
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, h1, sub_zero, hDual]
    simp
  have hb : ∀ a, ‖g a‖ ≤ ‖g‖ / 2 := by
    intro a
    rw [hAux a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖g b * (l a ⬝ᵥ (w b - v b))‖ ≤ ∑ _b : Fin m, ‖g‖ * (P * (A * ε)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          refine mul_le_mul (norm_le_pi_norm g b) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (norm_dot_product_le_dim_mul_norm_mul_norm2 _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hl a) (hWitness b) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      _ = ‖g‖ * (m * (P * (A * ε))) := by simp; ring
      _ ≤ ‖g‖ * (1 / 2) := mul_le_mul_of_nonneg_left hSmallPert (norm_nonneg _)
      _ = ‖g‖ / 2 := by ring
  have hg0 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hb
  have hzSpec3 : ‖g‖ = 0 := le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg g)
  intro a
  have := norm_le_pi_norm g a
  rw [hzSpec3] at this
  exact norm_le_zero_iff.1 this

private theorem continuous_value_frame (C : Pair N n) :
    Continuous (fun p : ComplexVec N × (Fin n → ComplexVec C.R) => C.valueFrame p.1 p.2) := by
  refine continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Pair.valueFrame, Fin.cons_zero]
    exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
  · simp only [Pair.valueFrame, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [evalFieldCombination]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun a : ComplexVec N × (Fin n → ComplexVec C.R) => a.2 j i := by fun_prop
    exact h1.mul ((MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst)

private theorem exists_radius_frame_persists (C : Pair N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ s₁ > 0, s₁ ≤ ρ ∧ ∀ (X : ℂ → ComplexVec N) c L (V : ℂ → ComplexVec N) Y, C.isBoundedDiskWithDualFrame T X c L → isBoundedAnalyticDisk T V →
      C.IsRegularFamily ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₁, ∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (Y t z) (c z) := by
  set T₁ : ℝ := max T 1 with hT₁
  have hOneLeT3 : 1 ≤ T₁ := le_max_right _ _
  have hT1Pos : 0 < T₁ := by linarith
  have hTLe7 : T ≤ T₁ := le_max_left _ _
  set ε : ℝ := 1 / (2 * (((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁))) with hε
  have hEpsPos : 0 < ε := by positivity
  have hSmallPert : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ 1 / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε := by
      push_cast
      have : (C.P : ℝ) * (T₁ * ε) ≤ ((C.P : ℝ) + 1) * T₁ * ε := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε = 1 / 2 := by
      rw [hε]; field_simp
    linarith
  set S := closedBall (0 : ComplexVec N × (Fin n → ComplexVec C.R)) (T₁ + 1) with hS
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (continuous_value_frame C).continuousOn) ε hEpsPos
  set s₁ : ℝ := min (min ρ 1) (min δ₁ 1 / (3 * T₁)) with hs₁
  have hsPos2 : 0 < s₁ := lt_min (lt_min hρ one_pos) (by positivity)
  refine ⟨s₁, hsPos2, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  have ht' : ‖t‖ < s₁ := by simpa using ht
  have htMemBall : ‖t‖ < ρ := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htLower : ‖t‖ < 1 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htLt : 3 * T₁ * ‖t‖ < min δ₁ 1 := by
    have h := ht'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have htBound5 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; exact htMemBall
  obtain ⟨hAnalytic49, W, R, hW, hR⟩ := hY
  obtain ⟨hGSq2, hYProp3, -⟩ := hR t htBound5
  have hXNe : ‖X z‖ ≤ T₁ := (hX.2.1.2.1 z hz).trans hTLe7
  have hcz : ‖c z‖ ≤ T₁ := (hX.2.2.1.2.1 z hz).trans hTLe7
  have hV8 : ‖V z‖ ≤ T₁ := (hV.2.1 z hz).trans hTLe7
  have hNormLe12 : ‖W z‖ ≤ T₁ := (hW.2.1 z hz).trans hTLe7
  have hFiltration : ‖R t z‖ ≤ T₁ := (hGSq2.2.1 z hz).trans hTLe7
  have hdiff : ‖Y t z - X z‖ ≤ 3 * T₁ * ‖t‖ := by
    rw [hYProp3 z hz]
    have heq : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by
      abel
    rw [heq]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ := by nlinarith
    calc ‖t • V z + t ^ 2 • W z + t ^ 3 • R t z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * T₁ + ‖t‖ ^ 3 * T₁ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul]; exact mul_le_mul_of_nonneg_left hV8 h0
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left hNormLe12 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left hFiltration (by positivity)
      _ ≤ 3 * T₁ * ‖t‖ := by nlinarith
  have hBasicBound : ‖Y t z - X z‖ < δ₁ := by linarith [min_le_left δ₁ 1]
  have hDistLe5 : ‖Y t z - X z‖ < 1 := by linarith [min_le_right δ₁ 1]
  have hMemX3 : (X z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have hUnitMem2 : (Y t z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (Y t z) (X z)
    linarith
  have hdist : dist (X z, c z) (Y t z, c z) < δ₁ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
    exact max_lt hBasicBound hδ₁
  have hApprox2 := hU _ hMemX3 _ hUnitMem2 hdist
  rw [dist_eq_norm] at hApprox2
  refine ⟨(hAnalytic49 t htBound5 z hz).2, ?_⟩
  refine linearIndependent_of_close_to_dual (L z) (C.valueFrame (X z) (c z)) (C.valueFrame (Y t z) (c z)) T₁ ε
    (fun a => (norm_le_pi_norm (L z) a).trans ((hX.2.2.2.2.1 z hz).trans hTLe7)) (hX.1 z hz).2
    (fun b => ?_) hT1Pos.le hSmallPert
  have := norm_le_pi_norm (C.valueFrame (X z) (c z) - C.valueFrame (Y t z) (c z)) b
  rw [Pi.sub_apply] at this
  exact this.trans hApprox2.le

private theorem triple_form_real_smul (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (y V : ComplexVec N) (r : ℝ) :
    C.tripleForm δ φ y (r • V) = r ^ 2 * C.tripleForm δ φ y V := by
  unfold MetricCone3.tripleForm
  rw [UniformTripleFormVariation.hermitian_form_real_smul, UniformTripleFormVariation.fubini_study_form_real_smul, UniformTripleFormVariation.levi_form_real_smul]
  ring

theorem disc_frame_perturbation_step : WeightedDiscVariationBoundStep := by
  intro hG hGEstimate hCMul hFAux3 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, hRho6, hRhoBound21, transcendence_basis_scaled_coords⟩ := exists_radius_frame_persists C.toPair ρ T hρ
  obtain ⟨s₀, hs₀, hEvalEq6⟩ := DiscVariationEstimates.uniform_tripleForm_variation_bound hFAux3 C δ φ ρ T hφ hρ η hη
  have hFLast := (hFAux3 N n C δ φ hφ).2.2.2
  have hFThird := (hFAux3 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hRho6 hs₀)] with s hs
  intro X c L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have hsLtRho1 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have hsBound4 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  have hb := transcendence_basis_scaled_coords X c L V Y hX hV hY
  have hRadius7 : ball (0 : ℂ) ρ₁ ⊆ ball (0 : ℂ) ρ := ball_subset_ball hRhoBound21
  obtain ⟨W, R, -, hYProp⟩ := hY.2
  have hAnalytic49 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (hRadius7 ht) z hz).1
  have hYNonneg : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (hYProp t (hRadius7 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self hRho6
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (hYProp 0 (hRadius7 h0)).2.1 z hz
  have hcan : AnalyticOnNhd ℂ c (closedBall 0 1) := hX.2.2.1.1
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => C.weightedLogGramPotential δ φ (Y t z) (c z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.weightedGreenEnergy δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - C.weightedLogGramPotential δ φ (X 0) (c 0) := by
    intro t ht
    subst hP
    rw [hFLast (Y t) c (fun z hz => (hAnalytic49 t ht z hz).comp (analyticAt_const.prod analyticAt_id)) hcan
      (fun z hz => hb t ht z hz), hYNonneg t ht]
  have hEnergyEq : C.weightedGreenEnergy δ φ X = Real.circleAverage (P 0) 0 1 - C.weightedLogGramPotential δ φ (X 0) (c 0) := by
    subst hP
    rw [hFLast X c hX.2.1.1 hcan (fun z hz => by rw [← hYX z hz]; exact hb 0 h0 z hz)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have hProdMem : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball hsLtRho1 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact DiscVariationEstimates.continuousOn_pair_frame_quantity hGEstimate C.toPair δ φ hφ _ Y c
      (fun p hp => (hAnalytic49 p.1 (hProdMem p hp).1 p.2 (hProdMem p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hcan p.2 (hProdMem p hp).2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt)
      (fun p hp => hb p.1 (hProdMem p hp).1 p.2 (hProdMem p hp).2)
  have habs : |s| = s := abs_of_pos hs0
  have hPCont : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := InterchangeOfCircleAverages.circleIntegrable_and_average_comm P s hPCont
  have hAvgCont := CircleIntegrabilityOfParameterAverages.circleIntegrable_first_circleAverage P s hPCont
  have hP0Cont : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have hEstimate26 := DiscVariationEstimates.continuousOn_tripleForm_sphere hFAux3 C δ φ T hφ X c L V hX hV
  have hK : EqOn (fun t => C.weightedGreenEnergy δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - C.weightedLogGramPotential δ φ (X 0) (c 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball hsLtRho1 ht)
  have hIntegral17 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - C.weightedLogGramPotential δ φ (X 0) (c 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 hIntegral17, ?_⟩
  have hAvgLe : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have hScaleAnalytic : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have hYAnalytic2 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z))
        (hAnalytic49 _ (hmem u hu) z hzClosed) (hScaleAnalytic u)
    have hbu : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u, C.IsPolyBasis (Y ((s : ℂ) * v) z) ((fun _ : ℂ => c z) v) :=
      fun u hu => Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v hWitness => hb _ hWitness z hzClosed
    have hIndexJ := CircleMeanBoundFromLeviForm.circleAverage_sub_center_le_of_levi hG (fun u => C.weightedLogGramPotential δ φ (Y ((s : ℂ) * u) z) (c z))
      (s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η))
      (fun u hu => (hFThird _ (fun _ => c z) u (hYAnalytic2 u hu) analyticAt_const (hbu u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(hFThird _ (fun _ => c z) u (hYAnalytic2 u hu') analyticAt_const (hbu u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, triple_form_real_smul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply hEvalEq6 X c L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at hIndexJ ⊢
    linarith
  have hSumIntegrable : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) 0 1 :=
    (hP0Cont.add (continuousOn_const.mul (hEstimate26.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono hAvgCont hSumIntegrable hAvgLe
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.tripleForm δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := hP0Cont.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.tripleForm δ φ (X z) (V z)) 0 1 := hEstimate26.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (hEstimate26.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.tripleForm δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, hEnergyEq]
  linarith

end ArithmeticCore.Hyperbolic2.Log2
