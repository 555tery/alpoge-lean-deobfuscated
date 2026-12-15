/- Reading edition
Establishes existence and uniqueness of ultraproduct filtrations under uniform
approximation and bounded mass, proves Gram convergence and transfers graded constructions
to the ultralimit.
-/

module

public import P.Auxiliary.S.SubquotientMapsAndFiltrationLimits
public import P.Auxiliary.S.StackedSubobjectUltralimit
public import P.Auxiliary.F.FiltrationMapsAndTruncation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
open MetricCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {M' : FiniteRankModel.{0} K}
  {U : FiniteRankModel.UltraLimit 𝒰 M M'} {C : ℝ}

theorem is_ultraproduct_filtration_iff {x : ∀ i, (M i).F} {y : M'.F} :
    isUltraproductFiltration U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.weightLevelSet fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => SubmoduleModel.stackSub fun i => (x i).step b) fun _ _ => SubmoduleModel.mem_stackSub, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => SubmoduleModel.stackSub (M := fun i => (M i).toSubmoduleModel) fun i => (x i).step b :=
    funext fun b => SubmoduleModel.Sub.ext fun w => (hA b w).trans SubmoduleModel.mem_stackSub.symm
  exact h a

theorem isUltraproductFiltration.unique2 {x : ∀ i, (M i).F} {y y' : M'.F} (h : isUltraproductFiltration U x y)
    (h' : isUltraproductFiltration U x y') : y = y' :=
  Filtration2.ext (funext fun a => (is_ultraproduct_filtration_iff.1 h a).trans (is_ultraproduct_filtration_iff.1 h' a).symm)

theorem uniformly_approximable_of_bounded {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).SupportedIn R) : uniformlyApproximableAlong 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).truncate_eq_self, dist_self]; exact hε.le⟩

theorem exists_common_truncation_finset {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s,
    uniformlyApproximableAlong 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).truncate2 A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [Filtration2.dist_truncate_mono (x j i) (Finset.le_sup (f := A) hj)]

theorem uniformlyApproximableAlong.pair2 {x y : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) (hy :
    uniformlyApproximableAlong 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε ∧ dist (y i) ((y i).truncate2 A) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common_truncation_finset Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem uniformlyApproximableAlong.norm_le_of_boundedBy (hC : ∀ i, (M i).mass2 ≤ C) {x : ∀ i, (M i).F} (hx :
    uniformlyApproximableAlong 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm2 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).truncate2 A) _).trans (add_le_add hi ?_)⟩
  exact ((Filtration2.truncate_supportedIn (x i) A).normFromZero_le_mul_sqrt_mass A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem uniformlyApproximableAlong.exists_ultraproduct_filtration (U : FiniteRankModel.UltraLimit 𝒰 M M') (hC : ∀ i,
    (M i).mass2 ≤ C) {x : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) :
    ∃ y, isUltraproductFiltration U x y := by
  obtain ⟨lim, h⟩ := (U.ultraLimitClass hC).exists_filtration_ultralimit C hC
  exact ⟨lim x, is_ultraproduct_filtration_iff.2 (h x x (hx.pair2 hx)).2.2⟩

theorem isUltraproductFiltration.tendsto_scaled_inner (hC : ∀ i, (M i).mass2 ≤ C) {x x' : ∀ i, (M i).F} (hx :
    uniformlyApproximableAlong 𝒰 x) (hx' : uniformlyApproximableAlong 𝒰 x')
    {y y' : M'.F} (h : isUltraproductFiltration U x y) (h' : isUltraproductFiltration U x' y') :
    Tendsto (fun i => pairing2 (x i) (x' i)) 𝒰 (𝓝 (pairing2 y y')) := by
  obtain ⟨lim, hlim⟩ := (U.ultraLimitClass hC).exists_filtration_ultralimit C hC
  rw [h.unique2 (is_ultraproduct_filtration_iff.2 (hlim x x (hx.pair2 hx)).2.2),
      h'.unique2 (is_ultraproduct_filtration_iff.2 (hlim x' x' (hx'.pair2 hx')).2.2),
    (hlim x x' (hx.pair2 hx')).1]
  obtain ⟨B, hB⟩ := hx.norm_le_of_boundedBy hC
  obtain ⟨B', hB'⟩ := hx'.norm_le_of_boundedBy hC
  refine tendsto_ultrafilterLimit_of_bounded 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (abs_inner_le_norm_mul_norm _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (normOf_nonneg _) ((normOf_nonneg _).trans hi.1)

theorem isUltraproductFiltration.dist_le2 (hC : ∀ i, (M i).mass2 ≤ C) {x x' : ∀ i, (M i).F} (hx :
    uniformlyApproximableAlong 𝒰 x) (hx' : uniformlyApproximableAlong 𝒰 x')
    {y y' : M'.F} (h : isUltraproductFiltration U x y) (h' : isUltraproductFiltration U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendsto_scaled_inner hC hx hx h).add (h'.tendsto_scaled_inner hC hx' hx' h')).sub
    ((h.tendsto_scaled_inner hC hx hx' h').const_mul 2)).sqrt
  simp only [inner_self, ← dist_sq_eq_norm_sq_sub_inner, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem isUltraproductFiltration.smul {x : ∀ i, (M i).F} {y : M'.F} (h : isUltraproductFiltration U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    isUltraproductFiltration U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine is_ultraproduct_filtration_iff.2 fun a => ?_
  simp only [Filtration2.smul_step_of_ne_zero hc]
  rw [is_ultraproduct_filtration_iff.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem is_ultraproduct_of_step_eq {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.weightLevelSet fun i => (x i).step a) = y.step a) :
    isUltraproductFiltration U x y := is_ultraproduct_filtration_iff.2 fun a => by simpa only [h] using y.left a

theorem isUltraproductFiltration.step_eq3 {x : ∀ i, (M i).F} {y : M'.F} (h : isUltraproductFiltration U x y)
    {R : ℕ} (hx : ∀ i, IsIntegerStep (x i) R) (a : ℝ) :
    (U.weightLevelSet fun i => (x i).step a) = y.step a := by
  rw [is_ultraproduct_filtration_iff.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.class_monotone fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.class_monotone fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem isUltraproductFiltration.isIntegerStep_even_smul {x : ∀ i, (M i).F} {y : M'.F} (h :
    isUltraproductFiltration U x y) {R : ℕ} (hx : ∀ i, IsIntegerStep (x i) R) :
    IsIntegerStep y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.step_eq3 hx, ← h.step_eq3 hx]
    exact congrArg U.weightLevelSet (funext fun i => (hx i).1 a)
  · rw [← h.step_eq3 hx, ← U.class_top]
    exact congrArg U.weightLevelSet (funext fun i => (hx i).2.1)
  · rw [← h.step_eq3 hx, ← U.class_bot]
    exact congrArg U.weightLevelSet (funext fun i => (hx i).2.2)

section CMFieldProperties2
variable {k : ℕ} {D : ∀ i, Data2 (M i) k} {D' : Data2 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.weightLevelSet fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem level_set_sigma_tensor {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.weightLevelSet fun i => productSub fun j => A j i) = productSub fun j => U.weightLevelSet (A j) := by
  simp only [productSub, U.levelSet_iInf]
  exact iInf_congr fun j => U.class_comap _ (A j)

include hg hR hz
theorem level_set_sections (e : ℕ) : (U.weightLevelSet fun i => (D i).product_le_sections e) = D'.product_le_sections e := by
  simp only [Data2.product_le_sections, hg, hR, U.levelSet_iInf, U.class_map, level_set_sigma_tensor, hz]
theorem level_set_shift_span (e e' : ℕ) : (U.weightLevelSet fun i => (D i).product_le_shiftSpan e e') = D'.product_le_shiftSpan e e' := by
  simp only [Data2.product_le_shiftSpan, U.levelSet_iSup, U.class_map, level_set_sections hg hR hz]
theorem level_set_saturated_family (e e' : ℕ) : (U.weightLevelSet fun i => (D i).product_le_saturatedFamily e e') =
    D'.product_le_saturatedFamily e e' := by
  have key : ∀ i, (D i).product_le_saturatedFamily e e' = ((D i).product_le_shiftSpan (min e (2 * D'.degree2 +
      1)) (e' + 2 * D'.degree2)).comap2
      (multMatrix D'.productPolynomial_mul e' (e' + 2 * D'.degree2)) := fun i => by
    have h₁ : (D i).degree2 = D'.degree2 := by rw [Data2.degree2, hR, Data2.degree2]
    have h₂ : (D i).productPolynomial_mul = D'.productPolynomial_mul := by rw [Data2.productPolynomial_mul,
        hg, hR, Data2.productPolynomial_mul]
    rw [Data2.product_le_saturatedFamily, h₂, h₁]
  simp only [key, U.class_comap, level_set_shift_span hg hR hz]
  rfl
theorem level_set_generic_fiber_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.weightLevelSet fun i => ((D i).supportFiltration.eval2 p).step a) = (D'.supportFiltration.eval2 p).step a := by
  have idx : ∀ i, (D i).stepIndex a = D'.stepIndex a := fun i => by rw [Data2.stepIndex, Data2.degree2, hR,
      Data2.stepIndex, Data2.degree2]
  simp only [Data2.supportFiltration_eval_step, idx, Data2.eval_generatedFamily_eq_diagonal _ _ hp, U.class_map,
      level_set_saturated_family hg hR hz]
end CMFieldProperties2

end AuxiliaryTheory.LocalModels
