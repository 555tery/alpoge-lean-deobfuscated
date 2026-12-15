/- Reading edition
Shows the pointwise witness condition is scale invariant, open in a margin sense, and
uniform near compact sets, and combines these to prove stability of admissible functions
under small perturbations.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.G.GramDeterminantFrameChanges
import P.Hyperbolicity.H.HomogeneousFrameScalingAndRadialForms

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Log2

open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameChangeProperties ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameScaling

variable {N n : ℕ}

private def witnessData (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (y : ComplexVec N) (c : Fin n → ComplexVec C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.tripleForm δ φ y (evalFieldCombination C.field y (c j)), ∑ j, projectiveMetricSq y (evalFieldCombination C.field y (c j)),
    blockMinGram (C.valueFrame y c) / normSq2 y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma witness_data_rescale (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (c : Fin n → ComplexVec C.R)
    {a : ℂ} (ha : a ≠ 0) :
    witnessData C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = witnessData C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have hFormEq6 := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have hWeightNonneg15 := fun W : ComplexVec N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := sum_norm_sq_pos hy.1
  simp only [witnessData, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [field_combination_rescale C.toPair ha]; simpa using hFormEq6 (evalFieldCombination C.field y (c j))
  · rw [field_combination_rescale C.toPair ha]; simpa using hWeightNonneg15 (evalFieldCombination C.field y (c j))
  · rw [weierstrassCoords_smul C.toPair ha, block_min_gram_smul hG, sum_norm_sq_smul6, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma continuousWithinAt_witness_data (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) (c : Fin n → ComplexVec C.R) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ContinuousWithinAt (fun z => witnessData C δ φ z c) C.periodPoints2 y := by
  obtain ⟨⟨H, hHEstimate, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [witnessData]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have hBounds2 : ContinuousWithinAt (fun z => (H z, z)) C.periodPoints2 y := (hHEstimate y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × ComplexVec N =>
        ∑ j, realQuadraticForm (Matrix.of m.1) (evalFieldCombination C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        continuous_matrix_quadratic_form2.comp (continuous_fst.prodMk ((continuous_shiftedDetExpansion2 _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt hBounds2).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : ComplexVec N × ComplexVec N => projectiveMetricSq q.1 q.2) ∘
        fun z => (z, evalFieldCombination C.field z (c j))) y :=
      ContinuousAt.comp (continuousAt_projective_form (V := evalFieldCombination C.field y (c j)) hy0)
        (continuous_id.prodMk (continuous_shiftedDetExpansion2 _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_block_min_gram.comp (continuous_weierstrassCoords C.toPair c)).continuousAt).div
      (continuous_sum_norm_sq6.pow _).continuousAt (pow_ne_zero _ (sum_norm_sq_pos hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma eventually_exists_nearby_witness (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y₀ : ComplexVec N} {c₀ : Fin n → ComplexVec C.R} (h₀ : C.IsPolyBasis y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (witnessData C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.periodPoints2 → ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.periodPoints2 := h₀.1
  have hpos : 0 < blockMinGram (C.valueFrame y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < blockMinGram (C.valueFrame z c₀) :=
    ((continuous_block_min_gram.comp (continuous_weierstrassCoords C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.periodPoints2] y₀, witnessData C δ φ z c₀ ∈ O :=
    (continuousWithinAt_witness_data hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z hGramPosZ hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp hGramPosZ⟩, hz2 hzC⟩

private lemma replace_scaled_frame_vector (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} {c : Fin n → ComplexVec C.R} (hc : C.IsPolyBasis y c) (j : Fin n)
    (b : ComplexVec C.R) (g : Fin (n + 1) → ℂ) (hb : evalFieldCombination C.value y b = ∑ i, g i • C.valueFrame y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.IsPolyBasis y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      blockMinGram (C.valueFrame y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * blockMinGram (C.valueFrame y c)) ∧
      ∑ i, C.tripleForm δ φ y (evalFieldCombination C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.tripleForm δ φ y (evalFieldCombination C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.tripleForm δ φ y (evalFieldCombination C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with hkDef2
  set c' : Fin n → ComplexVec C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have hDetNeZero2 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have hAction4 : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [hAction4, Matrix.det_one] at h
    simpa [hM₁] using h
  have hProdBound : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have hDetAux4 : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, hProdBound, hDetNeZero2]; ring
  have hDetAux : M.det ≠ 0 := by
    rw [hDetAux4]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have hFrameCond : (fun a => ∑ b', M a b' • C.valueFrame y c b') = C.valueFrame y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.valueFrame]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, hkDef2, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.valueFrame, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, shiftedDetExpansion_smul2]
      · have hNonzero : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne hNonzero, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.valueFrame, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, shiftedDetExpansion_smul2]
  obtain ⟨hli, hGramPos2⟩ := independent_and_gram_det_change_basis hG hc.2 M hDetAux
  rw [hFrameCond] at hli hGramPos2
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [hGramPos2, hDetAux4]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have hUpdate : (fun i => C.tripleForm δ φ y (evalFieldCombination C.field y (c' i))) = Function.update
        (fun i => C.tripleForm δ φ y (evalFieldCombination C.field y ((s : ℂ) • c i))) j
          (C.tripleForm δ φ y (evalFieldCombination C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.tripleForm δ φ y (evalFieldCombination C.field y v)) _ j _ i
    rw [show ∑ i, C.tripleForm δ φ y (evalFieldCombination C.field y (c' i)) =
        ∑ i, (fun i => C.tripleForm δ φ y (evalFieldCombination C.field y (c' i))) i from rfl, hUpdate,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [shiftedDetExpansion_smul2, tripleForm_smul hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma pointwise_of_not_mem_exceptional (hG : GramExistenceAndDeterminantChange) (hP : PairFrameProperties) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) (hn : 0 < n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2)
    (hyi : y ∉ C.openLocus) : C.IsGoodPoint3 δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, hFibreCoord⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → ComplexVec N := Fin.cons y fun j => evalFieldCombination C.field y (c j) with hB
  set e : Fin (n + 1) → ComplexVec C.R := Fin.cons ce c with he
  have heB : ∀ i, evalFieldCombination C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have hEventually50 : ∀ i, evalFieldCombination C.value y (e i) = C.valueFrame y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.valueFrame] using hFibreCoord
    · simp [he, Pair.valueFrame]
  have hNotIndep : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, hSplit8, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hNotIndep
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := hSplit8
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : ComplexVec C.R := ∑ i, g i • e i with hbDef
  have hFieldZero : evalFieldCombination C.field y b = 0 := by
    rw [hbDef, eval_combination_sum]
    simp only [shiftedDetExpansion_smul2, heB]
    exact hSplit8
  have hValueEq11 : evalFieldCombination C.value y b = ∑ i, g i • C.valueFrame y c i := by
    rw [hbDef, eval_combination_sum]
    simp only [shiftedDetExpansion_smul2, hEventually50]
  have h0 : C.tripleForm δ φ y 0 = 0 := by simpa using tripleForm_radial_eq_zero hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.tripleForm δ φ y (evalFieldCombination C.field y (c i))
  set E := Real.exp (-φ y) * normSq2 y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have hsSq : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have hGramPos2 : 0 < blockMinGram (C.valueFrame y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * blockMinGram (C.valueFrame y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) hGramPos2
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have hEPos12 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have htSq2 : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos hEPos12 hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hEPos12 hX)
  obtain ⟨hbasis, hScaledGramPos, hFormEq6⟩ := replace_scaled_frame_vector hG hF hφ hc j b g hValueEq11 hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [hFormEq6, hFieldZero, h0, mul_zero, zero_add, hsSq]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [hScaledGramPos, htSq2, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma pointwise_of_negative_direction (hG : GramExistenceAndDeterminantChange) (hP : PairFrameProperties) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) (hn : 0 < n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2)
    {V : ComplexVec N} (hV : C.IsTangent2 y V) (hneg : C.tripleForm δ φ y V < 0) : C.IsGoodPoint3 δ φ y := by
  by_cases hyi : y ∈ C.openLocus
  swap
  · exact pointwise_of_not_mem_exceptional hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, hSpan⟩ := C.fibre y hy
  obtain ⟨b, hMemV⟩ := hSpan.mpr hyi.2 V hV
  obtain ⟨a₀, a, hMapIdentity2, hFieldZero⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with hgDef
  have hValueEq11 : evalFieldCombination C.value y b = ∑ i, g i • C.valueFrame y c i := by
    rw [hMapIdentity2, Fin.sum_univ_succ]
    simp [hgDef, Pair.valueFrame]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hV7 : V = a₀ • y := by
      rw [← hMemV, hFieldZero]
      simp [h]
    rw [hV7, tripleForm_radial_eq_zero hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have hGMul : g j.succ ≠ 0 := by simpa [hgDef] using hj
  set f := C.tripleForm δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.tripleForm δ φ y (evalFieldCombination C.field y (c i))
  set E := Real.exp (-φ y) * normSq2 y ^ ((n + 1) * (C.k + 1))
  have hGramPos2 : 0 < blockMinGram (C.valueFrame y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * blockMinGram (C.valueFrame y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hGMul
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) hGramPos2
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have hEPos12 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hNonneg : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have hQPos : 0 < Q := div_pos hEPos12 hP0
  set t : ℝ := Real.sqrt (A + Q)
  have htSq2 : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, hScaledGramPos, hFormEq6⟩ := replace_scaled_frame_vector hG hF hφ hc j b g hValueEq11 hGMul one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [hFormEq6, hMemV, htSq2, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQPos.le hneg.le
    have hK := le_abs_self K
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [hScaledGramPos]
    change E < t ^ 2 * P
    rw [htSq2, add_mul]
    have : 0 ≤ A * P := mul_nonneg hNonneg hP0.le
    have hE := le_abs_self E
    linarith

private lemma pointwise_iff_exists_witness_data {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {y : ComplexVec N}
    (hy : y ∈ C.periodPoints2) : C.IsGoodPoint3 δ φ y ↔ ∃ c, C.IsPolyBasis y c ∧
      (witnessData C δ φ y c).1 < n ∧ Real.exp (-(witnessData C δ φ y c).2.2.2) < (witnessData C δ φ y c).2.2.1 := by
  have hpos : 0 < normSq2 y ^ ((n + 1) * (C.k + 1)) := pow_pos (sum_norm_sq_pos hy.1) _
  simp only [MetricCone3.IsGoodPoint3, witnessData, lt_div_iff₀ hpos]

private def marginRegion (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma isOpen_margin_region (m η : ℝ) : IsOpen (marginRegion m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma margin_region_antitone (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → marginRegion m η ⊆ marginRegion m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma exists_positive_margin {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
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

private lemma exists_witness_with_margin {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {y : ComplexVec N}
    (hy : y ∈ C.periodPoints2) (h : C.IsGoodPoint3 δ φ y) :
    ∃ η > 0, ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ marginRegion n η := by
  obtain ⟨c, hc, h1, h2⟩ := (pointwise_iff_exists_witness_data hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exists_positive_margin (b := (witnessData C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma uniform_margin_near_compact (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {S : Set (ComplexVec N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.periodPoints2 → ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.periodPoints2 →
      ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', hHalf, ht⟩
    have hMin2 : 0 < min η η' := lt_min hη hHalf
    refine ⟨min η η', hMin2, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy hYMem
      obtain ⟨c, hc, hBoundC4⟩ := hy hYMem
      exact ⟨c, hc, hmono _ _ hMin2 (min_le_left _ _) hBoundC4⟩
    · filter_upwards [ht] with y hy hYMem
      obtain ⟨c, hc, hBoundC4⟩ := hy hYMem
      exact ⟨c, hc, hmono _ _ hMin2 (min_le_right _ _) hBoundC4⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, hComapOver⟩ := h x hx
    have hEventually50 := eventually_exists_nearby_witness hG hF hφ hc₀ ((hO η).mem_nhds hComapOver)
    refine ⟨interior {y | y ∈ C.periodPoints2 → ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hEventually50), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma uniform_margin_from_unit_slice (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.periodPoints2, normSq2 y = 1 → ∃ η > 0, ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.periodPoints2, ∃ c, C.IsPolyBasis y c ∧ witnessData C δ φ y c ∈ O η := by
  obtain ⟨η, hη, hEventually50⟩ := uniform_margin_near_compact hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := sum_norm_sq_pos hy.1
  set r : ℝ := Real.sqrt (normSq2 y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.periodPoints2 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : normSq2 (a • y) = 1 := by
    rw [sum_norm_sq_smul6]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, hBoundC4⟩ := hEventually50.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hYY : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := frame_condition_rescale hC ha' hc
    rwa [hYY] at this
  · have := witness_data_rescale hG hF hφ hay c ha' (δ := δ)
    rw [hYY] at this
    rwa [this]

private lemma exists_admissible_constant (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hP : PairFrameProperties) (hF : FormRepresentationInput)
    {C : MetricCone3 N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.isAdmissibleWeight2 δ fun _ => a := by
  have hPhiNonneg : isScaleInvariantSmooth (fun _ : ComplexVec N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, hMargin⟩ := uniform_margin_from_unit_slice hG hC hF (C := C) (δ := δ) hPhiNonneg
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.tripleForm δ (fun _ => 0) y (evalFieldCombination C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have hsSq : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : evalFieldCombination C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.valueFrame y c i := by
        simp [Pi.single_apply, Pair.valueFrame]
      obtain ⟨hc', hGramPos2, hsum⟩ := replace_scaled_frame_vector hG hF hPhiNonneg hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' hGramPos2 hsum
      have hK : C.tripleForm δ (fun _ => 0) y (evalFieldCombination C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.tripleForm δ (fun _ => 0) y (evalFieldCombination C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.tripleForm δ (fun _ => 0) y (evalFieldCombination C.field y (c i)))).symm
      have hSumRewrite2 : ∑ i, C.tripleForm δ (fun _ => 0) y (evalFieldCombination C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < blockMinGram (C.valueFrame y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have hScaledGramPos : 0 < blockMinGram (C.valueFrame y fun i => (s : ℂ) • c i) := by
        rw [hGramPos2]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have hDivBound : 0 < (witnessData C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos hScaledGramPos (pow_pos (sum_norm_sq_pos hy.1) _)
      refine ⟨_, half_pos hDivBound, _, hc', ?_, half_lt_self hDivBound⟩
      show ∑ i, C.tripleForm δ (fun _ => 0) y (evalFieldCombination C.field y ((s : ℂ) • c i)) < n
      rw [hSumRewrite2, hsSq]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := hMargin y hy
  have hFormEq6 : ∀ V, C.tripleForm δ (fun _ => -Real.log m) y V = C.tripleForm δ (fun _ => 0) y V := by
    intro V; simp [MetricCone3.tripleForm, leviForm2]
  refine (pointwise_iff_exists_witness_data hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [witnessData, hFormEq6] using hsum
  · simpa [witnessData, Real.exp_log hm] using hlt

private lemma eventually_admissible_parameter (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n}
    {δ : ℝ} {φ : ComplexVec N → ℝ} (h : C.isAdmissibleWeight2 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.isAdmissibleWeight2 δ' φ := by
  obtain ⟨η, hη, hMargin⟩ := uniform_margin_from_unit_slice hG hC hF h.1 (isOpen_margin_region n) (margin_region_antitone n)
    (fun y hy _ => exists_witness_with_margin hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' hDeltaPos
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := hMargin y hy
  have hWeightNonneg15 : ∀ j, 0 ≤ projectiveMetricSq y (evalFieldCombination C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (evalFieldCombination C.field y (c j)) |>.2.1
  have hj : ∀ j, C.tripleForm δ' φ y (evalFieldCombination C.field y (c j)) ≤
      C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) + η * projectiveMetricSq y (evalFieldCombination C.field y (c j)) := by
    intro j
    set V := evalFieldCombination C.field y (c j)
    have e : C.tripleForm δ' φ y V = C.tripleForm δ φ y V + (δ' - δ) * (C.tripleForm (δ + 1) φ y V - C.tripleForm δ φ y V) := by
      simp only [MetricCone3.tripleForm]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.tripleForm (δ + 1) φ y V - C.tripleForm δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * projectiveMetricSq y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [hWeightNonneg15 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * projectiveMetricSq y V) ≤ η * projectiveMetricSq y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDeltaPos.le (hWeightNonneg15 j)
    linarith
  have hsum : ∑ j, C.tripleForm δ' φ y (evalFieldCombination C.field y (c j)) ≤ ∑ j, C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) +
      η * |∑ j, projectiveMetricSq y (evalFieldCombination C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hWeightNonneg15 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (pointwise_iff_exists_witness_data hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [witnessData]; linarith)) h2

private lemma pointwise_smul (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) {a : ℂ} (ha : a ≠ 0)
    (h : C.IsGoodPoint3 δ φ y) : C.IsGoodPoint3 δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (pointwise_iff_exists_witness_data hy).1 h
  have hay : a • y ∈ C.periodPoints2 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := witness_data_rescale hG hF hφ hy c ha (δ := δ)
  refine (pointwise_iff_exists_witness_data hay).2 ⟨_, frame_condition_rescale hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma uniform_perturbation_near_compact (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {S : Set (ComplexVec N)} (hSC : S ⊆ C.periodPoints2) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.IsGoodPoint3 δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.periodPoints2 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.IsTangent2 y V → leviForm2 ψ y V ≤ leviForm2 φ y V + η * projectiveMetricSq y V) → C.IsGoodPoint3 δ ψ y := by
  obtain ⟨η, hη, hEventually50⟩ := uniform_margin_near_compact hG hF hφ hS (isOpen_margin_region n)
    (margin_region_antitone n) (fun y hy => exists_witness_with_margin (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [hEventually50] with y hy hYMem ψ hψ hFibreBound
  obtain ⟨c, hc, h1, h2⟩ := hy hYMem
  have hWeightNonneg15 : ∀ j, 0 ≤ projectiveMetricSq y (evalFieldCombination C.field y (c j)) := fun j =>
    ((hG N 0).2 y hYMem.1).2 (evalFieldCombination C.field y (c j)) |>.2.1
  have hj : ∀ j, C.tripleForm δ ψ y (evalFieldCombination C.field y (c j)) ≤
      C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) + η * projectiveMetricSq y (evalFieldCombination C.field y (c j)) := by
    intro j
    have := hFibreBound (evalFieldCombination C.field y (c j)) ((C.fibre y hYMem).1 (c j))
    simp only [MetricCone3.tripleForm]; linarith
  have hsum : ∑ j, C.tripleForm δ ψ y (evalFieldCombination C.field y (c j)) ≤ ∑ j, C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) +
      η * |∑ j, projectiveMetricSq y (evalFieldCombination C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hWeightNonneg15 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < normSq2 y ^ ((n + 1) * (C.k + 1)) := pow_pos (sum_norm_sq_pos hYMem.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * normSq2 y ^ ((n + 1) * (C.k + 1)) < blockMinGram (C.valueFrame y c) := by
    have := h2; simp only [witnessData] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem cone_witness_stability : AdmissibleWeightStabilityStep := by
  intro hG hC hP hF N n C δ hn
  refine ⟨exists_admissible_constant hG hC hP hF δ hn, fun φ hφ => eventually_admissible_parameter hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => pointwise_smul hG hC hF hφ hy ha h,
      pointwise_of_not_mem_exceptional hG hP hF hφ hn hy, fun V hV hneg => pointwise_of_negative_direction hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => uniform_perturbation_near_compact hG hF hφ hSC hS h⟩

end ArithmeticCore.Hyperbolic2.Log2
