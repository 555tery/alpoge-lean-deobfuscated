/- Reading edition
Shows that inertia preserves discrete orders by comparing equal orders and computing the
scaling factor on a uniformizer, then deduces valuation invariance.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses
public import P.Arithmetic.N.NormalizedValuationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Approximation3

variable {L : Type} [Field L] [NumberField L]

theorem ord_one4 (w : pairConsistencyIndicator L) : ord2 w (1 : L) = 0 := by
  unfold ord2
  rw [map_one, WithZero.log_one, neg_zero]

theorem ord_inv_of_ne_zero (w : pairConsistencyIndicator L) {y : L} (hy : y ≠ 0) : ord2 w y⁻¹ = -ord2 w y := by
  have h := order_mul21 w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, ord_one4] at h
  omega

theorem valuation_aut_le_one_of_inertia {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (hγ : ActsTriviallyOnResidueField2 w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem valuation_aut_lt_one_of_inertia {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (hγ : ActsTriviallyOnResidueField2 w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem inertia_ord_nonneg {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (hγ : ActsTriviallyOnResidueField2 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ ord2 w y) : 0 ≤ ord2 w (γ y) :=
  (valuation_one_iff_order_zero_and_sign2 w ((map_ne_zero γ).2 hy)).1.1
    (valuation_aut_le_one_of_inertia hγ ((valuation_one_iff_order_zero_and_sign2 w hy).1.2 h))

theorem inertia_ord_pos {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (hγ : ActsTriviallyOnResidueField2 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < ord2 w y) : 0 < ord2 w (γ y) := by
  have hGammaY : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have hWitness : w.valuation L y < 1 := lt_of_le_of_ne ((valuation_one_iff_order_zero_and_sign2 w hy).1.2 h.le)
    fun he => by
      have := (valuation_one_iff_order_zero_and_sign2 w hy).2.1 he
      omega
  have hv' := valuation_aut_lt_one_of_inertia hγ hWitness
  have h1 := (valuation_one_iff_order_zero_and_sign2 w hGammaY).1.1 hv'.le
  have h2 : ord2 w (γ y) ≠ 0 := fun h0 => hv'.ne ((valuation_one_iff_order_zero_and_sign2 w hGammaY).2.2 h0)
  omega

theorem inertia_ord_eq_of_ord_eq {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (hγ : ActsTriviallyOnResidueField2 w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : ord2 w y = ord2 w z) : ord2 w (γ y) = ord2 w (γ z) := by
  have hGammaY : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have hGammaZ : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := inertia_ord_nonneg hγ (div_ne_zero hy hz) (by rw [order_div11 w hy hz]; omega)
  have b := inertia_ord_nonneg hγ (div_ne_zero hz hy) (by rw [order_div11 w hz hy]; omega)
  rw [map_div₀, order_div11 w hGammaY hGammaZ] at a
  rw [map_div₀, order_div11 w hGammaZ hGammaY] at b
  omega

theorem inertia_ord_eq_mul_uniformizer_ord {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (hγ : ActsTriviallyOnResidueField2 w γ) {π : L} (hπ : ord2 w π = 1)
    {y : L} (hy : y ≠ 0) : ord2 w (γ y) = ord2 w y * ord2 w (γ π) := by
  have hPiNeZero : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [ord2] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (ord2 w y)
  · have h1 : ord2 w y = ord2 w (π ^ n) := by rw [order_pow23, hπ, hn, mul_one]
    rw [inertia_ord_eq_of_ord_eq hγ hy (pow_ne_zero                   n hPiNeZero) h1, map_pow, order_pow23, hn]
  · have h1 : ord2 w y⁻¹ = ord2 w (π ^ n) := by rw [ord_inv_of_ne_zero w hy, order_pow23, hπ, hn, mul_one, neg_neg]
    have h2 := inertia_ord_eq_of_ord_eq hγ (inv_ne_zero                 hy) (pow_ne_zero n hPiNeZero) h1
    rw [map_inv₀, ord_inv_of_ne_zero w ((map_ne_zero              γ).2 hy), map_pow, order_pow23] at h2
    rw [hn]
    linear_combination -h2

end ArithmeticCore.UniformSelection.PolyNorms

theorem ArithmeticCore.UniformSelection.PolyNorms.inertia_preserves_valuation2 : ArithmeticCore.UniformSelection.PolyNorms.InertiaPreservesValuation := by
  intro L _ _ w γ hγ y
  obtain ⟨π, hValPi⟩ := w.valuation_exists_uniformizer L
  have hπ : ArithmeticCore.UniformSelection.Core.ord2 w π = 1 := by
    unfold ArithmeticCore.UniformSelection.Core.ord2
    rw [hValPi]
    simp
  have hPiNeZero : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [ArithmeticCore.UniformSelection.Core.ord2] at hπ
  have hk : 0 < ArithmeticCore.UniformSelection.Core.ord2 w (γ π) :=
    ArithmeticCore.UniformSelection.PolyNorms.inertia_ord_pos hγ hPiNeZero (by rw [hπ]; exact one_pos)
  have h1 := ArithmeticCore.UniformSelection.PolyNorms.inertia_ord_eq_mul_uniformizer_ord hγ hπ ((map_ne_zero γ.symm).2 hPiNeZero)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have hkBound5 : ArithmeticCore.UniformSelection.Core.ord2 w (γ π) = 1 := by
    have ha : 1 ≤ ArithmeticCore.UniformSelection.Core.ord2 w (γ.symm π) := by
      by_contra hc
      have hc' : ArithmeticCore.UniformSelection.Core.ord2 w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ ArithmeticCore.UniformSelection.Core.ord2 w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := ArithmeticCore.UniformSelection.PolyNorms.inertia_ord_eq_mul_uniformizer_ord hγ hπ hy
    rw [hkBound5, mul_one] at h2
    unfold ArithmeticCore.UniformSelection.Core.ord2 at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
