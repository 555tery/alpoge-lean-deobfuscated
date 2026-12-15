/- Reading edition
Uses kernel inclusions and tangent dimensions to construct value frames, characterize
regular points, compare Gram determinants locally and lift chart derivatives analytically.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.PolynomialGradientAndEulerIdentity
import P.Hyperbolicity.C.ConeTangentEquationsAndRank

noncomputable section

open Metric Set Filter Topology Module

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

private def rowCombinationMap {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    ComplexVec R →ₗ[ℂ] ComplexVec P where
  toFun := evalFieldCombination σ y
  map_add' c d := by
    funext l
    simp [evalFieldCombination, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [evalFieldCombination, Finset.mul_sum, mul_assoc]

private lemma row_combination_map_apply {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (c : ComplexVec R) :
    rowCombinationMap σ y c = evalFieldCombination σ y c := rfl

private def tangentSubmodule2 (C : Cone N n) (y : ComplexVec N) : Submodule ℂ (ComplexVec N) where
  carrier := {V | C.IsTangent2 y V}
  add_mem' {V W} hV hW j := by
    have h1 : evalGradient (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : evalGradient (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show evalGradient (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : evalGradient (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show evalGradient (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma linear_independent_of_ker_le {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma ker_value_le_ker_field {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    LinearMap.ker (rowCombinationMap C.value y) ≤ LinearMap.ker (rowCombinationMap C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, row_combination_map_apply] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma finrank_range_value {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    finrank ℂ (LinearMap.range (rowCombinationMap C.value y)) = n + 1 := by
  have h : rowCombinationMap C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, row_combination_map_apply, Finset.sum_apply]
    simp [evalFieldCombination, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma range_rowCombination_le_cone {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    LinearMap.range (rowCombinationMap C.field y) ≤ tangentSubmodule2 C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma finrank_tangent_space (hC : ConeGeometry3) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    finrank ℂ (tangentSubmodule2 C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, hSpan, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : tangentSubmodule2 C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → ComplexVec N)) :=
    le_antisymm (fun W hW => hSpan _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma range_field_combination_eq_tangent_space {y : ComplexVec N} (hy : y ∈ C.openLocus) :
    LinearMap.range (rowCombinationMap C.field y) = tangentSubmodule2 C.toCone y := by
  refine le_antisymm (C.range_rowCombination_le_cone hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma mem_tripleUltrafilter_of_cone_le_range {y : ComplexVec N} (hy : y ∈ C.periodPoints2)
    (h : tangentSubmodule2 C.toCone y ≤ LinearMap.range (rowCombinationMap C.field y)) : y ∈ C.openLocus := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma ker_field_le_ker_value (hC : ConeGeometry3) {y : ComplexVec N} (hy : y ∈ C.openLocus) :
    LinearMap.ker (rowCombinationMap C.field y) ≤ LinearMap.ker (rowCombinationMap C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (rowCombinationMap C.field y)
  have hWitness := LinearMap.finrank_range_add_finrank_ker (rowCombinationMap C.value y)
  rw [C.range_field_combination_eq_tangent_space hy, C.finrank_tangent_space hC hy.1] at hf
  rw [C.finrank_range_value hy.1] at hWitness
  exact (Submodule.eq_of_le_of_finrank_eq (C.ker_value_le_ker_field hy.1) (by omega)).symm.le

private lemma exists_euler_coefficients {y : ComplexVec N} (hy : y ∈ C.periodPoints2) : ∃ d : ComplexVec C.R,
    evalFieldCombination C.field y d = y ∧ evalFieldCombination C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma value_frame_eq_cons_combination {y : ComplexVec N} {d : ComplexVec C.R}
    (hd : evalFieldCombination C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → ComplexVec C.R) :
    C.valueFrame y c = fun a => evalFieldCombination C.value y ((Fin.cons d c : Fin (n + 1) → ComplexVec C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.valueFrame, hd]

private lemma field_frame_eq_cons_combination {y : ComplexVec N} {d : ComplexVec C.R} (hd : evalFieldCombination C.field y d = y)
    (c : Fin n → ComplexVec C.R) : (Fin.cons y fun j => evalFieldCombination C.field y (c j) : Fin (n + 1) → ComplexVec N) =
      fun a => evalFieldCombination C.field y ((Fin.cons d c : Fin (n + 1) → ComplexVec C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma field_relation_of_value_relation {y : ComplexVec N} (hy : y ∈ C.periodPoints2) {m : ℕ} (d d' : Fin m → ComplexVec C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, evalFieldCombination C.value y (d a) = ∑ b, M a b • evalFieldCombination C.value y (d' b)) (a : Fin m) :
    evalFieldCombination C.field y (d a) = ∑ b, M a b • evalFieldCombination C.field y (d' b) := by
  have h1 : rowCombinationMap C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, row_combination_map_apply]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.ker_value_le_ker_field hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, row_combination_map_apply] at h2
  exact sub_eq_zero.mp h2

private lemma span_value_frame_eq_range {y : ComplexVec N} {c : Fin n → ComplexVec C.R} (hc : C.IsPolyBasis y c) :
    Submodule.span ℂ (Set.range (C.valueFrame y c)) = LinearMap.range (rowCombinationMap C.value y) := by
  obtain ⟨d, -, hd⟩ := C.exists_euler_coefficients hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.value_frame_eq_cons_combination hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.finrank_range_value hc.1]

private lemma exists_value_frame {y : ComplexVec N} (hy : y ∈ C.periodPoints2) : ∃ c, C.IsPolyBasis y c := by
  obtain ⟨d₀, hf, hWitness⟩ := C.exists_euler_coefficients hy
  have he : evalFieldCombination C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (rowCombinationMap C.value y) := h0
    have := C.ker_value_le_ker_field hy hk
    rw [LinearMap.mem_ker, row_combination_map_apply, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → ComplexVec C.R,
      LinearIndependent ℂ fun a => evalFieldCombination C.value y ((Fin.cons d₀ c : Fin (m + 1) → ComplexVec C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → ComplexVec C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (rowCombinationMap C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨evalFieldCombination C.value y ((Fin.cons d₀ c : Fin (m + 1) → ComplexVec C.R) a),
        LinearMap.mem_range_self (rowCombinationMap C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.finrank_range_value hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have hMapEq12 := hx.map' W.subtype (Submodule.ker_subtype W)
      convert hMapEq12 using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, row_combination_map_apply]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.value_frame_eq_cons_combination hWitness c]; exact hc⟩

private lemma exists_common_frame_coefficients {y : ComplexVec N} {c : Fin n → ComplexVec C.R} (hc : C.IsPolyBasis y c) (b : ComplexVec C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), evalFieldCombination C.value y b = a₀ • C.valueFrame y c 0 + ∑ j, a j • evalFieldCombination C.value y (c j) ∧
      evalFieldCombination C.field y b = a₀ • y + ∑ j, a j • evalFieldCombination C.field y (c j) := by
  obtain ⟨d₀, hf, hWitness⟩ := C.exists_euler_coefficients hc.1
  have hb : evalFieldCombination C.value y b ∈ Submodule.span ℂ (Set.range (C.valueFrame y c)) := by
    rw [C.span_value_frame_eq_range hc]
    exact LinearMap.mem_range_self (rowCombinationMap C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have hRowExpansion : ∀ a : Fin (n + 1), evalFieldCombination C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        evalFieldCombination C.value y ((Fin.cons d₀ c : Fin (n + 1) → ComplexVec C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.value_frame_eq_cons_combination hWitness c]
  have hDerivEq19 := C.field_relation_of_value_relation hc.1 (fun _ => b) (Fin.cons d₀ c) _ hRowExpansion 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.valueFrame]
  · rw [hDerivEq19, Fin.sum_univ_succ]
    simp [hf]

private lemma regular_iff_field_frame (hC : ConeGeometry3) {y : ComplexVec N} {c : Fin n → ComplexVec C.R} (hc : C.IsPolyBasis y c) :
    y ∈ C.openLocus ↔ C.IsFrame2 y (Fin.cons y fun j => evalFieldCombination C.field y (c j)) := by
  obtain ⟨d₀, hf, hWitness⟩ := C.exists_euler_coefficients hc.1
  rw [C.field_frame_eq_cons_combination hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.range_rowCombination_le_cone hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.value_frame_eq_cons_combination hWitness c] at hli
    exact linear_independent_of_ker_le (rowCombinationMap C.field y) (rowCombinationMap C.value y) (C.ker_field_le_ker_value hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.mem_tripleUltrafilter_of_cone_le_range hc.1
    have hle : Submodule.span ℂ (Set.range fun a => evalFieldCombination C.field y ((Fin.cons d₀ c : Fin (n + 1) → ComplexVec C.R) a))
        ≤ tangentSubmodule2 C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.finrank_tangent_space hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (rowCombinationMap C.field y) _)

private lemma regular_smul (hC : ConeGeometry3) {y : ComplexVec N} (hy : y ∈ C.openLocus) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.openLocus := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.periodPoints2 := (hs a ha).1
  apply C.mem_tripleUltrafilter_of_cone_le_range hay
  intro V hV
  have hYGood : C.IsTangent2 y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (rowCombinationMap C.field y) := by
    rw [C.range_field_combination_eq_tangent_space hy]
    exact hYGood
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have hPowBound8 : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [row_combination_map_apply, evalFieldCombination, Pi.smul_apply, smul_eq_mul,
    ArithmeticCore.Hyperbolic2.PolynomialGradientEuler.eval_smul_of_is_homogeneous17 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma continuous_gram_det {k M : ℕ} : Continuous (blockMinGram : (Fin k → ComplexVec M) → ℝ) := by
  unfold blockMinGram
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → ComplexVec M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma continuous_sq_norm {M : ℕ} : Continuous (normSq2 : ComplexVec M → ℝ) := by
  unfold normSq2
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma sq_norm_pos_of_ne_zero {M : ℕ} {y : ComplexVec M} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold normSq2
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_row_combination {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : ComplexVec R) :
    Continuous fun y : ComplexVec N => evalFieldCombination σ y c := by
  unfold evalFieldCombination
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma continuous_value_frame (c : Fin n → ComplexVec C.R) : Continuous fun x => C.valueFrame x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.valueFrame, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.valueFrame, Fin.cons_succ]
    exact continuous_row_combination _ _

private lemma continuous_field_frame (c : Fin n → ComplexVec C.R) :
    Continuous fun x => (Fin.cons x fun j => evalFieldCombination C.field x (c j) : Fin (n + 1) → ComplexVec N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using continuous_row_combination C.field (c j)

private lemma exists_local_frame_bound (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {y : ComplexVec N} (hy : y ∈ C.openLocus) :
    ∃ A, ∀ᶠ x in 𝓝[C.periodPoints2] y, C.SlopeInequality2 x A := by
  obtain ⟨c, hc⟩ := C.exists_value_frame hy.1
  set F : ComplexVec N → Fin (n + 1) → ComplexVec N := fun x => Fin.cons x fun j => evalFieldCombination C.field x (c j)
  have hFc : Continuous F := C.continuous_field_frame c
  have hVc : Continuous fun x => C.valueFrame x c := C.continuous_value_frame c
  have hq : Continuous fun x => normSq2 x ^ ((n + 1) * C.k) * blockMinGram (F x) :=
    (continuous_sq_norm.pow _).mul (continuous_gram_det.comp hFc)
  have hAevalY : 0 < blockMinGram (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.regular_iff_field_frame hC hc).mp hy).2.2
  have hYGood : 0 < blockMinGram (C.valueFrame y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < normSq2 y := sq_norm_pos_of_ne_zero hy.1.1
  set g := blockMinGram (C.valueFrame y c)
  set q := normSq2 y ^ ((n + 1) * C.k) * blockMinGram (F y)
  have hQPos2 : 0 < q := mul_pos (pow_pos hny _) hAevalY
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have hExp : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < blockMinGram (C.valueFrame x c) :=
    continuousAt_const.eventually_lt (continuous_gram_det.comp hVc).continuousAt hYGood
  have h2 : ∀ᶠ x in 𝓝 y, blockMinGram (C.valueFrame x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (normSq2 x ^ ((n + 1) * C.k) * blockMinGram (F x)) := by
    refine (continuous_gram_det.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [hExp, div_mul_cancel₀ _ hQPos2.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x hXSqBound
  intro b
  obtain ⟨d, hDf2, hWeightEq⟩ := C.exists_euler_coefficients hx
  have hbx : C.IsPolyBasis x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.valueFrame x b a ∈ Submodule.span ℂ (Set.range (C.valueFrame x c)) := by
    intro a
    rw [C.span_value_frame_eq_range hbx, C.value_frame_eq_cons_combination hWeightEq b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have hRowExpansion : C.valueFrame x b = fun a => ∑ e, M a e • C.valueFrame x c e := funext fun a => (hM a).symm
  have hDerivEq19 : (Fin.cons x fun j => evalFieldCombination C.field x (b j) : Fin (n + 1) → ComplexVec N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => evalFieldCombination C.field x ((Fin.cons d c : Fin (n + 1) → ComplexVec C.R) a) :=
      C.field_frame_eq_cons_combination hDf2 c
    rw [C.field_frame_eq_cons_combination hDf2 b, hF']
    funext a
    refine C.field_relation_of_value_relation hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.value_frame_eq_cons_combination hWeightEq b, C.value_frame_eq_cons_combination hWeightEq c] at h
    exact h.symm
  rw [hRowExpansion, hDerivEq19, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * blockMinGram (C.valueFrame x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (normSq2 x ^ ((n + 1) * C.k) * blockMinGram (F x))) :=
        mul_le_mul_of_nonneg_left hXSqBound.le (by positivity)
    _ = _ := by ring

private lemma analyticAt_matrix_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma analyticAt_inv_matrix_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analyticAt_matrix_det hM).inv h₀).mul (analyticAt_matrix_det fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma exists_analytic_derivative_lift (hC : ConeGeometry3) (χ : ComplexVec n → ComplexVec N) (t₀ : ComplexVec n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.openLocus) (hF : ∀ᶠ t in 𝓝 t₀, C.IsFrame2 (χ t) (chartFrame2 χ t)) :
    ∃ c : ComplexVec n → Fin n → ComplexVec C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.IsPolyBasis (χ t) (c t) ∧ ∀ j, evalFieldCombination C.field (χ t) (c t j) = fderiv ℂ χ t (restrictToVar j) := by
  have hF₀ : C.IsFrame2 (χ t₀) (chartFrame2 χ t₀) := hF.self_of_nhds
  have hRealization : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (PolynomialGradientEuler.analytic_at_mv_polynomial_eval7 p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : ComplexVec C.R, evalFieldCombination C.field (χ t₀) d = chartFrame2 χ t₀ a := by
    intro a
    have hmem : chartFrame2 χ t₀ a ∈ tangentSubmodule2 C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.range_field_combination_eq_tangent_space hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : ComplexVec n → Fin (n + 1) → ComplexVec N := fun t a => evalFieldCombination C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = chartFrame2 χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := ConeTangentRank.exists_minor_det_ne_zero_of_independent (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : ComplexVec n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have hMEstimate : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, evalFieldCombination]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hRealization _)
  have hDetAux4 : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (analyticAt_matrix_det hMEstimate).continuousAt.eventually_ne hβ
  set w : Fin n → ComplexVec n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (restrictToVar j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (restrictToVar j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (ComplexVec N) (restrictToVar j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → ComplexVec n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (analyticAt_inv_matrix_entry hMEstimate hβ b a)).mul analyticAt_const
  · filter_upwards [hF, hDetAux4] with t hT8 hdt
    have hPoint4 : χ t ∈ C.periodPoints2 := hT8.1
    have hli : LinearIndependent ℂ (B t) := ConeTangentRank.indep_rows_of_nonzero_minor (B t) β hdt
    have hSpan : Submodule.span ℂ (Set.range (B t)) = tangentSubmodule2 C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.range_rowCombination_le_cone hPoint4 (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.finrank_tangent_space hC hPoint4]
    have hDerivEq19 : ∀ j, evalFieldCombination C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (restrictToVar j) := by
      intro j
      have hmem : fderiv ℂ χ t (restrictToVar j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [hSpan]
        have h1 := hT8.2.1 j.succ
        simp only [chartFrame2, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have hMemSpan : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← hMemSpan, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← row_combination_map_apply, map_sum]
      simp only [map_smul, row_combination_map_apply]
      rw [hgm]
      exact hg
    refine ⟨⟨hPoint4, ?_⟩, hDerivEq19⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.exists_euler_coefficients hPoint4
    rw [C.value_frame_eq_cons_combination hd₂]
    have h2 := C.field_frame_eq_cons_combination hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => evalFieldCombination C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → ComplexVec N) =
        chartFrame2 χ t := by
      simp only [hDerivEq19]
      rfl
    rw [h3] at h2
    exact linear_independent_of_ker_le (rowCombinationMap C.value (χ t)) (rowCombinationMap C.field (χ t)) (C.ker_value_le_ker_field hPoint4)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → ComplexVec C.R) (h2 ▸ hT8.2.2)

end Pair

theorem initial_input : FrameExistenceStep := by
  intro hG hC N n C y hy
  refine ⟨C.exists_value_frame hy, fun c hc => ⟨C.exists_common_frame_coefficients hc, C.regular_iff_field_frame hC hc⟩,
    fun hi => ⟨fun a ha => C.regular_smul hC hi ha, C.exists_local_frame_bound hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.exists_analytic_derivative_lift hC χ t₀ hχ (h0 ▸ hi) hF

end ArithmeticCore.Hyperbolic2.Log2
