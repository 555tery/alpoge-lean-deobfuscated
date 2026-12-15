/- Reading edition
Uses scale invariance and compactness of the unit slice to obtain uniform margins for cone
frame inequalities and stability under parameter and weight perturbations.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.G.GramDeterminantFrameChanges

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameChangeProperties

variable {N n : ℕ}

private def frameInvariants (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (y : ComplexVec N) (V : Fin n → ComplexVec N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.tripleForm δ φ y (V j), ∑ j, projectiveMetricSq y (V j),
    blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N) / normSq2 y ^ (n + 1), φ y)

private lemma isFrame_smul (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {C : Cone N n} {y : ComplexVec N}
    {V : Fin n → ComplexVec N} {c : ℂ} (hc : c ≠ 0) (h : C.IsFrame2 y (Fin.cons y V)) :
    C.IsFrame2 (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have hFourK := ((hC N n C).2.2 y hy).1 c hc
  rw [fin_cons_smul_eq_smul_cons]
  refine ⟨hFourK.1, fun a => ?_, ?_⟩
  · intro j
    have := hFourK.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → ComplexVec N))).2.1
    rw [← hg', block_min_gram_smul hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma frame_invariants_smul (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (V : Fin n → ComplexVec N)
    {c : ℂ} (hc : c ≠ 0) : frameInvariants C δ φ (c • y) (c • V) = frameInvariants C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have hEvalEq6 := ((hb y hy).2 · |>.2.2 c 0 hc)
  have hNonneg57 := fun W : ComplexVec N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := sum_norm_sq_pos hy.1
  simp only [frameInvariants, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using hEvalEq6 (V j)
  · simpa using hNonneg57 (V j)
  · rw [fin_cons_smul_eq_smul_cons, block_min_gram_smul hG, sum_norm_sq_smul6]
    field_simp
    ring

private lemma continuousWithinAt_frame_invariants (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {p : ComplexVec N × (Fin n → ComplexVec N)} (hp : p.1 ∈ C.periodPoints2) :
    ContinuousWithinAt (fun q : ComplexVec N × (Fin n → ComplexVec N) => frameInvariants C δ φ q.1 q.2)
      {q | q.1 ∈ C.periodPoints2} p := by
  obtain ⟨⟨H, hHEstimate, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [frameInvariants]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have hBounds2 : ContinuousWithinAt (fun q : ComplexVec N × (Fin n → ComplexVec N) => (H q.1, q.2))
        {q | q.1 ∈ C.periodPoints2} p :=
      ((hHEstimate p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → ComplexVec N) =>
        ∑ j, realQuadraticForm (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        continuous_matrix_quadratic_form2.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt hBounds2).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hNondeg : ContinuousAt (fun q : ComplexVec N × (Fin n → ComplexVec N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : ComplexVec N × ComplexVec N => projectiveMetricSq q.1 q.2) ∘
        fun q : ComplexVec N × (Fin n → ComplexVec N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (continuousAt_projective_form (V := p.2 j) hy) hNondeg
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : ComplexVec N × (Fin n → ComplexVec N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → ComplexVec N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((continuous_block_min_gram.comp hcons).continuousAt).div
      ((continuous_sum_norm_sq6.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (sum_norm_sq_pos hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma eventually_exists_nearby_frame (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y₀ : ComplexVec N}
    {V₀ : Fin n → ComplexVec N} (h₀ : C.IsFrame2 y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (frameInvariants C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.periodPoints2 → ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.periodPoints2 := h₀.1
  obtain ⟨-, -, hConeAt⟩ := hC N n C.toCone
  obtain ⟨-, -, -, hRecover, hcover⟩ := hConeAt y₀ hy₀
  obtain ⟨χ, hχ, hInitial, hfr⟩ := hRecover V₀ h₀
  obtain ⟨hChiNeZero, hTailNonneg⟩ := Fin.cons_injective2 hInitial
  set g : ComplexVec n → ComplexVec N × (Fin n → ComplexVec N) := fun t => (χ t, fun j => fderiv ℂ χ t (restrictToVar j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, hChiNeZero, Prod.mk.injEq, true_and]
    exact hTailNonneg
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have hMain : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.periodPoints2}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : ComplexVec n), frameInvariants C δ φ (g t).1 (g t).2 ∈ O :=
    ((continuousWithinAt_frame_invariants hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp hMain) hO
  have hW : {t | C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ frameInvariants C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ hChiNeZero hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, htMemO⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (restrictToVar j), isFrame_smul hG hC hc htF, ?_⟩
  rw [frame_invariants_smul hG hF hφ htF.1 _ hc]
  exact htMemO

private lemma triple_form_smul_direction (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (c : ℂ) (V : ComplexVec N) :
    C.tripleForm δ φ y (c • V) = ‖c‖ ^ 2 * C.tripleForm δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [realQuadraticForm, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma triple_form_radial_eq_zero (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (a : ℂ) : C.tripleForm δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := triple_form_smul_direction hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma exists_frame_zero_weight_sum_lt (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    {C : MetricCone3 N n} {δ : ℝ} (hn : 0 < n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ ∑ j, C.tripleForm δ (fun _ => 0) y (V j) < n := by
  have hφ : isScaleInvariantSmooth (fun _ : ComplexVec N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, hFrame31⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.tripleForm δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have htSq3 : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have htPos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have hDet24 : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, htPos.ne']
  obtain ⟨hli, -⟩ := independent_and_gram_det_change_basis hG hFrame31.2.2 _ hDet24
  have hSumEq44 : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → ComplexVec N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → ComplexVec N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, hSumEq44 ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using hFrame31.2.1 0
    · simpa using tangent_smul2 (hFrame31.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.tripleForm δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [triple_form_smul_direction hF hφ hy]
      simp [Complex.norm_real, abs_of_pos htPos]
    rw [hsum, htSq3]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma admissible_at_of_triple_form_neg (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) {V : ComplexVec N}
    (hV : C.IsTangent2 y V) (hneg : C.tripleForm δ φ y V < 0) : C.IsGoodPoint3 δ φ y := by
  have hConeAt := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, hFrame31⟩ := hConeAt.2.1
  set B : Fin (n + 1) → ComplexVec N := Fin.cons y V₀ with hBDef
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hConeAt.2.2.1 B hFrame31 V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, triple_form_radial_eq_zero hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.tripleForm δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.tripleForm δ φ y (V₀ i)
  set E := Real.exp (-φ y) * normSq2 y ^ (n + 1)
  have hg : 0 < blockMinGram B := ((hG N (n + 1)).1 B).2.1.mpr hFrame31.2.2
  set P := ‖a k‖ ^ 2 * blockMinGram B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hNonneg : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have hQNonneg : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg hNonneg hQNonneg
  have hMulEvalBound : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQNonneg hneg.le
    have hK := le_abs_self K
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg hNonneg hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have htSq3 : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → ComplexVec N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have hDet24 : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have hSumEq44 : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → ComplexVec N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → ComplexVec N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have htPos : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have hDetAux : M.det ≠ 0 := by rw [hDet24]; exact mul_ne_zero (by exact_mod_cast htPos.ne') hj
  obtain ⟨hli, hPos60⟩ := independent_and_gram_det_change_basis hG hFrame31.2.2 M hDetAux
  rw [hSumEq44] at hli hPos60
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using hFrame31.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using tangent_smul2 hV (t : ℂ)
      · simpa [W, h, B] using hFrame31.2.1 i'.succ
  · have hUpdate : (fun i => C.tripleForm δ φ y (W i)) =
        Function.update (fun i => C.tripleForm δ φ y (V₀ i)) j (C.tripleForm δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.tripleForm δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.tripleForm δ φ y (W i) = C.tripleForm δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.tripleForm δ φ y (W i) = ∑ i, (fun i => C.tripleForm δ φ y (W i)) i from rfl, hUpdate,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, triple_form_smul_direction hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htPos, htSq3]
    linarith
  · rw [hPos60, hDet24, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htPos, htSq3,
      mul_assoc]
    exact hsP


private lemma pointwise_iff_frame_invariants {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {y : ComplexVec N}
    (hy : y ∈ C.periodPoints2) : C.IsGoodPoint3 δ φ y ↔ ∃ V, C.IsFrame2 y (Fin.cons y V) ∧
      (frameInvariants C δ φ y V).1 < n ∧ Real.exp (-(frameInvariants C δ φ y V).2.2.2) < (frameInvariants C δ φ y V).2.2.1 := by
  have hpos : 0 < normSq2 y ^ (n + 1) := pow_pos (sum_norm_sq_pos hy.1) _
  simp only [MetricCone3.IsGoodPoint3, frameInvariants, lt_div_iff₀ hpos]

private lemma exists_pos_margin_for_strict_bounds {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private def marginRegion (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma is_open_margin_region (m η : ℝ) : IsOpen (marginRegion m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma margin_region_antitone (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → marginRegion m η ⊆ marginRegion m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma exists_frame_margin_of_admissible_at {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {y : ComplexVec N}
    (hy : y ∈ C.periodPoints2) (h : C.IsGoodPoint3 δ φ y) :
    ∃ η > 0, ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ marginRegion n η := by
  obtain ⟨V, hV, h1, h2⟩ := (pointwise_iff_frame_invariants hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exists_pos_margin_for_strict_bounds (b := (frameInvariants C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma exists_uniform_frame_margin_near_compact (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {S : Set (ComplexVec N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.periodPoints2 →
      ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.periodPoints2 →
      ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', hHalf, ht⟩
    have hMin2 : 0 < min η η' := lt_min hη hHalf
    refine ⟨min η η', hMin2, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy hYMem
      obtain ⟨V, hV, hMemIff10⟩ := hy hYMem
      exact ⟨V, hV, hmono _ _ hMin2 (min_le_left _ _) hMemIff10⟩
    · filter_upwards [ht] with y hy hYMem
      obtain ⟨V, hV, hMemIff10⟩ := hy hYMem
      exact ⟨V, hV, hmono _ _ hMin2 (min_le_right _ _) hMemIff10⟩
  · intro x hx
    obtain ⟨η, hη, V₀, hFrame31, hComapOver⟩ := h x hx
    have hEventually54 := eventually_exists_nearby_frame hG hC hF hφ hFrame31 ((hO η).mem_nhds hComapOver)
    refine ⟨interior {y | y ∈ C.periodPoints2 → ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hEventually54), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma exists_uniform_frame_margin_of_unit (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.periodPoints2, normSq2 y = 1 → ∃ η > 0, ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.periodPoints2, ∃ V, C.IsFrame2 y (Fin.cons y V) ∧ frameInvariants C δ φ y V ∈ O η := by
  obtain ⟨η, hη, hEventually54⟩ := exists_uniform_frame_margin_near_compact hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := sum_norm_sq_pos hy.1
  set r : ℝ := Real.sqrt (normSq2 y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have hSmulMem14 : c • y ∈ C.periodPoints2 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : normSq2 (c • y) = 1 := by
    rw [sum_norm_sq_smul6]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, hMemIff10⟩ := hEventually54.self_of_nhdsSet (c • y) ⟨hSmulMem14, hnorm⟩ hSmulMem14
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hYY : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := isFrame_smul hG hC hc' hV
    rwa [hYY] at this
  · have := frame_invariants_smul hG hF hφ hSmulMem14 V hc' (δ := δ)
    rw [hYY] at this
    rwa [this]

private lemma triple_form_const_eq_zero_weight (C : MetricCone3 N n) (δ a : ℝ) (y V : ComplexVec N) :
    C.tripleForm δ (fun _ => a) y V = C.tripleForm δ (fun _ => 0) y V := by
  simp [MetricCone3.tripleForm, leviForm2]

private lemma smooth_invariant_const (a : ℝ) : isScaleInvariantSmooth (fun _ : ComplexVec N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma exists_admissible_const (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.isAdmissibleWeight2 δ fun _ => a := by
  obtain ⟨m, hm, hMargin2⟩ := exists_uniform_frame_margin_of_unit hG hC hF (C := C) (δ := δ) (smooth_invariant_const 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := exists_frame_zero_weight_sum_lt hG hC hF (δ := δ) hn hy
      have hPos60 : 0 < blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have hDivBound : 0 < (frameInvariants C δ (fun _ => 0) y V).2.2.1 :=
        div_pos hPos60 (pow_pos (sum_norm_sq_pos hy.1) _)
      exact ⟨_, half_pos hDivBound, V, hV, hsum, half_lt_self hDivBound⟩)
  refine ⟨-Real.log m, smooth_invariant_const _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := hMargin2 y hy
  refine (pointwise_iff_frame_invariants hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [frameInvariants, triple_form_const_eq_zero_weight] using hsum
  · simpa [frameInvariants, Real.exp_log hm] using hlt

private lemma eventually_admissible_of_admissible (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    {δ : ℝ} {φ : ComplexVec N → ℝ} (h : C.isAdmissibleWeight2 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.isAdmissibleWeight2 δ' φ := by
  obtain ⟨η, hη, hMargin2⟩ := exists_uniform_frame_margin_of_unit hG hC hF h.1 (is_open_margin_region n) (margin_region_antitone n)
    (fun y hy _ => exists_frame_margin_of_admissible_at hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' hDeltaPos
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨V, hV, h1, h2⟩ := hMargin2 y hy
  have hNonneg57 : ∀ j, 0 ≤ projectiveMetricSq y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.tripleForm δ' φ y (V j) ≤ C.tripleForm δ φ y (V j) + η * projectiveMetricSq y (V j) := by
    intro j
    have e : C.tripleForm δ' φ y (V j) = C.tripleForm δ φ y (V j) +
        (δ' - δ) * (C.tripleForm (δ + 1) φ y (V j) - C.tripleForm δ φ y (V j)) := by
      simp only [MetricCone3.tripleForm]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.tripleForm (δ + 1) φ y (V j) - C.tripleForm δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * projectiveMetricSq y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [hNonneg57 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * projectiveMetricSq y (V j)) ≤ η * projectiveMetricSq y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDeltaPos.le (hNonneg57 j)
    linarith
  have hsum : ∑ j, C.tripleForm δ' φ y (V j) ≤ ∑ j, C.tripleForm δ φ y (V j) + η * |∑ j, projectiveMetricSq y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hNonneg57 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (pointwise_iff_frame_invariants hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [frameInvariants]; linarith)) h2

private lemma admissible_at_smul (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) {c : ℂ} (hc : c ≠ 0)
    (h : C.IsGoodPoint3 δ φ y) : C.IsGoodPoint3 δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (pointwise_iff_frame_invariants hy).1 h
  have hSmulMem14 : c • y ∈ C.periodPoints2 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := frame_invariants_smul hG hF hφ hy V hc (δ := δ)
  refine (pointwise_iff_frame_invariants hSmulMem14).2 ⟨c • V, isFrame_smul hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma uniform_admissibility_near_compact (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {S : Set (ComplexVec N)}
    (hSC : S ⊆ C.periodPoints2) (hS : IsCompact S) (h : ∀ y ∈ S, C.IsGoodPoint3 δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.periodPoints2 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.IsTangent2 y V → leviForm2 ψ y V ≤ leviForm2 φ y V + η * projectiveMetricSq y V) → C.IsGoodPoint3 δ ψ y := by
  obtain ⟨η, hη, hEventually54⟩ := exists_uniform_frame_margin_near_compact hG hC hF hφ hS (is_open_margin_region n)
    (margin_region_antitone n) (fun y hy => exists_frame_margin_of_admissible_at (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [hEventually54] with y hy hYMem ψ hψ hPsiLe2
  obtain ⟨V, hV, h1, h2⟩ := hy hYMem
  have hNonneg57 : ∀ j, 0 ≤ projectiveMetricSq y (V j) := fun j => ((hG N 0).2 y hYMem.1).2 (V j) |>.2.1
  have hj : ∀ j, C.tripleForm δ ψ y (V j) ≤ C.tripleForm δ φ y (V j) + η * projectiveMetricSq y (V j) := by
    intro j
    have := hPsiLe2 (V j) (by simpa using hV.2.1 j.succ)
    simp only [MetricCone3.tripleForm]; linarith
  have hsum : ∑ j, C.tripleForm δ ψ y (V j) ≤ ∑ j, C.tripleForm δ φ y (V j) + η * |∑ j, projectiveMetricSq y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hNonneg57 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < normSq2 y ^ (n + 1) := pow_pos (sum_norm_sq_pos hYMem.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * normSq2 y ^ (n + 1) < blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N) := by
    have := h2; simp only [frameInvariants] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem cone_witness_stability : AdmissibleWeightStabilityStep := by
  intro hG hC hF N n C δ hn
  refine ⟨exists_admissible_const hG hC hF δ hn, fun φ hφ => eventually_admissible_of_admissible hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => admissible_at_smul hG hC hF hφ hy hc h,
      fun V hV hneg => admissible_at_of_triple_form_neg hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => uniform_admissibility_near_compact hG hC hF hφ hSC hS h⟩

end ArithmeticCore.Hyperbolic2
