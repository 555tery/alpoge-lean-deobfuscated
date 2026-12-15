/- Reading edition
Establishes summability over compatible matrices and combines lattice coefficient
estimates to bound a finite order between a counting function and a weighted convolution.
-/

module
public import P.AdditionalResults.M.MatrixSubspacesAndModularProducts
import all P.Consequences.T.TriangularFactorsOfTruncatedSeries
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail
    exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

theorem summable_exp_neg_det (τ₁ τ₂ : ℍ) {a : ℝ} (ha : 0 < a) :
    Summable fun X : {X // IsMobiusTransform X τ₁ τ₂} => exp (-(a * (X.1.det : ℝ))) := by
  have inj : Function.Injective fun X : {X // IsMobiusTransform X τ₁ τ₂} => X.1 1 := fun X Y e => by
    have e0 : X.1 1 0 = Y.1 1 0 := congrFun e 0
    have e1 : X.1 1 1 = Y.1 1 1 := congrFun e 1
    have h := X.2.2
    rw [e0, e1, ← Y.2.2] at h
    have a0 : X.1 0 0 = Y.1 0 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h
    have a1 : X.1 0 1 = Y.1 0 1 := by simpa [a0] using h
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  refine (((EisensteinSeries.summable_norm_eisSummand (k := 4) (by norm_num) τ₁).comp_injective inj).mul_left
    (2 * (τ₁.im / (a * τ₂.im)) ^ 2)).of_nonneg_of_le (fun _ => (exp_pos _).le) fun X => ?_
  have d : (0 : ℝ) < X.1.det := Int.cast_pos.2 X.2.1
  have re := congrArg Complex.re X.2.2
  have im := congrArg Complex.im X.2.2
  have one_le_y := τ₁.im_pos
  have y2 := τ₂.im_pos
  have k : ‖(X.1 1 0 : ℂ) * τ₁ + X.1 1 1‖ ^ 2 = X.1.det * τ₁.im / τ₂.im := by
    rw [eq_div_iff y2.ne', Complex.sq_norm, Complex.normSq_apply, det_fin_two]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      coe_re, coe_im] at re im ⊢
    push_cast
    linear_combination (X.1 1 0 * τ₁.im) * re - (X.1 1 0 * τ₁.re + X.1 1 1) * im
  have e : 2 * (τ₁.im / (a * τ₂.im)) ^ 2 * ‖EisensteinSeries.eisSummand 4 (X.1 1) τ₁‖ = ((a * X.1.det) ^ 2 / 2)⁻¹ := by
    rw [EisensteinSeries.eisSummand, norm_zpow, _root_.zpow_neg, show (4 : ℤ) = (2 * 2 : ℕ) from rfl, zpow_natCast,
      pow_mul, k]
    field_simp
  rw [Function.comp_apply, e, exp_neg]
  have := mul_pos ha d
  exact inv_anti₀ (by positivity) (by linarith [quadratic_le_exp_of_nonneg this.le])

theorem summable_weight_compatible (i : ℕ) {y : ℕ} (hy : 1 ≤ y) (U : Sub p) (τ₁ τ₂ : ℍ) :
    Summable fun X : {X // IsMobiusTransform X τ₁ τ₂} => wt i y U (reduceMod p X.1) X.1.det := by
  have r : 0 < √(y : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 hy)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ((summable_exp_neg_det τ₁ τ₂ (a := 2 * π / √y) (by positivity)).add
    ((summable_exp_neg_det τ₁ τ₂ (a := 2 * π * √y / p ^ 2) (by positivity)).mul_left (y / p ^ (4 - i) : ℝ))).of_nonneg_of_le
    (fun _ => weight_nonneg3 _ _ _ _ _) fun X => add_le_add ?_ ?_ <;> split_ifs
  · exact le_of_eq (by congr 1; ring)
  · positivity
  · exact le_of_eq (by congr 2; ring)
  · positivity

theorem IsAdmissibleData.latticeCoeff_le_scaled_weight (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    {X : EntrywiseBound} (h : 0 < X.det) :
    (latticeCoeff c ψ X : ℝ) ≤ 2 * N₀ * wt t.1 t.2 ψ (reduceMod p X) X.det := by
  have w := weight_nonneg3 t.1 t.2 ψ (reduceMod p X) X.det
  obtain ⟨-, -, -, hLow4, -, -, mem_closure_int, -⟩ := H.2.2 ψ hψ
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
  unfold latticeCoeff
  split_ifs
  · rw [Int.cast_zero]; positivity
  rcases le_or_gt m m₀ with k | k
  · have := (mem_closure_int m (reduceMod p X) (by omega) k (by rw [LargeGaloisImages.H.det_reduce, hm, Int.cast_natCast])).2
    rwa [hm, Int.cast_natCast]
  · rw [hLow4 _ _ (by omega), Int.cast_zero]; positivity

theorem IsAdmissibleData.le_latticeCoeff_of_small_matrix (H : IsAdmissibleData t N₀ m₀ c F) (hψ :
    ψ.IsAdmissible13 t) (y2 : t.2 ≤ p ^ (4 - t.1)) {X : EntrywiseBound}
    (h : 0 < X.det) (hWitness : IsSmallMatrix t.2 ψ X) : (N₀ : ℤ) ≤ 1200 * latticeCoeff c ψ X := by
  obtain ⟨-, -, -, -, -, -, mem_closure_int, -⟩ := H.2.2 ψ hψ
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
  obtain ⟨a, b, d⟩ := hWitness
  rw [hm] at d
  have d' : m ^ 2 ≤ t.2 := by exact_mod_cast d
  have m0 : 0 < m := by omega
  have k : m ≤ m₀ := le_trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ((d'.trans y2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))) H.2.1
  unfold latticeCoeff
  rw [if_neg fun ⟨k, g, e⟩ => a (by rw [e, LargeGaloisImages.H.reduce_smul3]; simp)]
  have h1 := (mem_closure_int m (reduceMod p X) m0 k (by rw [LargeGaloisImages.H.det_reduce, hm, Int.cast_natCast])).1
  have r : (m : ℝ) ≤ √t.2 := le_sqrt_of_sq_le (by exact_mod_cast d')
  have hrZeroCond : (0 : ℝ) < √t.2 := (Nat.cast_pos.2 m0).trans_le r
  have h2 : (600 : ℝ)⁻¹ ≤ wt t.1 t.2 ψ (reduceMod p X) m := by
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [if_pos b]
    refine (inv_anti₀ (exp_pos _) exp_two_pi_lt_six_hundred.le).trans ?_
    rw [← exp_neg, exp_le_exp, le_div_iff₀ hrZeroCond]
    nlinarith [pi_pos]
  rw [hm, ← Int.cast_le (R := ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N₀)]

theorem exists_order_between_lo_and_convolve (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    (one_le_y : 1 ≤ t.2) (y2 : t.2 ≤ p ^ (4 - t.1)) (τ₁ τ₂ : ℍ)
    (o : ℕ∞) (lo' : ∀ s : Finset EntrywiseBound, (∀ X ∈ s, IsMobiusTransform X τ₁ τ₂ ∧ -X ∉ s) →
      ((24 * ∑ X ∈ s, latticeCoeff c ψ X).toNat : ℕ∞) ≤ o)
    (hi : ∃ s : Finset EntrywiseBound, (∀ X ∈ s, IsMobiusTransform X τ₁ τ₂) ∧ o ≤ (24 * ∑ X ∈ s, latticeCoeff c ψ X).toNat) :
    ∃ μ : ℕ, o = μ ∧ N₀ * lo t.2 ψ τ₁ τ₂ ≤ 100 * μ ∧ μ ≤ 100 * N₀ * weightedIsogenySum t.1 t.2 ψ τ₁ τ₂ := by
  classical
  obtain ⟨s, hs, ho⟩ := hi
  lift o to ℕ using ne_top_of_le_ne_top (ENat.coe_ne_top _) ho with μ
  refine ⟨μ, rfl, ?_, ?_⟩
  · unfold lo
    by_cases f : {X | IsMobiusTransform X τ₁ τ₂ ∧ IsSmallMatrix t.2 ψ X}.Finite
    swap
    · rw [Set.Infinite.ncard f]; omega
    rw [Set.ncard_eq_toFinset_card _ f]
    set S := f.toFinset
    have hS : ∀ X, X ∈ S ↔ IsMobiusTransform X τ₁ τ₂ ∧ IsSmallMatrix t.2 ψ X := fun X => f.mem_toFinset
    set s' := S.filter fun X => 0 < X 0 0 ∨ X 0 0 = 0 ∧ 0 < X 1 0
    have h1 := ENat.coe_le_coe.1 (lo' s' fun X a => ⟨((hS X).1 (Finset.mem_filter.1 a).1).1, fun b => by
      have a := (Finset.mem_filter.1 a).2
      have b := (Finset.mem_filter.1 b).2
      simp only [neg_apply] at b
      omega⟩)
    have h2 : S ⊆ s' ∪ s'.image Neg.neg := fun X a => by
      obtain ⟨a1, a2, a3, hMulLeftLe⟩ := (hS X).1 a
      by_cases b : 0 < X 0 0 ∨ X 0 0 = 0 ∧ 0 < X 1 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a, b⟩)
      have r : reduceMod p (-X) = -reduceMod p X := by ext; simp
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-X, Finset.mem_filter.2 ⟨(hS _).2
        ⟨neg_one_smul ℤ X ▸ (LargeGaloisImages.H.affineCompatible_smul_iff (by simp)).2 a1, r ▸ neg_ne_zero.2 a2, r ▸ neg_mem a3,
          by simpa [det_neg] using hMulLeftLe⟩, ?_⟩, neg_neg X⟩)
      have : ¬(X 0 0 = 0 ∧ X 1 0 = 0) := fun z => by simpa [det_fin_two, z] using a1.1
      simp only [neg_apply]
      omega
    have h3 : S.card ≤ s'.card + s'.card := (Finset.card_le_card h2).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have h4 := Finset.card_nsmul_le_sum s' (fun X => 1200 * latticeCoeff c ψ X) N₀ fun X a =>
      have a := (hS X).1 (Finset.mem_filter.1 a).1
      H.le_latticeCoeff_of_small_matrix hψ y2 a.1.1 a.2
    rw [← Finset.mul_sum, nsmul_eq_mul, ← Nat.cast_mul, mul_comm s'.card] at h4
    have := Nat.mul_le_mul_left N₀ h3
    rw [mul_add] at this
    have h5 : (24 * ∑ i ∈ s', latticeCoeff c ψ i).toNat ≤ μ ∧ ((N₀ * s'.card : ℕ) : ℤ) ≤ 1200 * ∑ i ∈ s', latticeCoeff c ψ i :=
      ⟨h1, h4⟩
    omega
  · have m0 : 0 ≤ weightedIsogenySum t.1 t.2 ψ τ₁ τ₂ := tsum_nonneg fun _ => weight_nonneg3 _ _ _ _ _
    have h1 : ∑ X ∈ s, wt t.1 t.2 ψ (reduceMod p X) X.det ≤ weightedIsogenySum t.1 t.2 ψ τ₁ τ₂ := by
      rw [← Finset.sum_subtype_of_mem _ hs]
      exact (summable_weight_compatible t.1 one_le_y ψ τ₁ τ₂).sum_le_tsum _ fun _ _ => weight_nonneg3 _ _ _ _ _
    have h2 := Finset.sum_le_sum fun X a => H.latticeCoeff_le_scaled_weight hψ (hs X a).1
    rw [← Finset.mul_sum, ← Int.cast_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N₀)
    have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) m0
    have h5 := ENat.coe_le_coe.1 ho
    generalize ∑ X ∈ s, latticeCoeff c ψ X = z at h2 h5
    rcases (by omega : μ = 0 ∨ (μ : ℤ) ≤ 24 * z) with rfl | h6
    · rw [Nat.cast_zero]; linarith
    · have h7 : (μ : ℝ) ≤ 24 * z := by exact_mod_cast h6
      linarith

end LargeGaloisImages.E
