/- Reading edition
Proves weighted masses are monotone and finite and nonzero, sums geometric weights over
exponent tuples to two to the n, and derives the existence of a truncation level and
parameter that make a scaled mass sum small.
-/

module
public import Q.SpecialSubvarieties.M.MassProductEstimates

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace Count2

lemma mass_mono {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : WittMultiIndex n m → Prop}
    (h : ∀ a, A a → B a) : mass2 x w A ≤ mass2 x w B := by
  unfold mass2
  exact ENNReal.tsum_le_tsum fun a => by split_ifs with h1 h2 <;> simp_all
lemma field_point_ext_of_base_change {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h
lemma mass_ne_zero_ne_top {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    mass2 (n := n) (m := m) x (linearSlotWeight p) (fun _ => True) ≠ 0 ∧
    mass2 (n := n) (m := m) x (linearSlotWeight p) (fun _ => True) ≠ ⊤ := by
  rw [mass_univ_eq_prod]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ => ENNReal.inv_ne_zero.2
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), ENNReal.prod_ne_top fun v _ =>
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx ?_)).ne'⟩
  simp [linearSlotWeight, hp.ne']
lemma tsum_half_pow_sum (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simpa [Finset.prod_pow_eq_pow_sum, ENNReal.one_sub_inv_two] using
    tsum_prod_pow_eq_prod_inv fun _ : Fin n => (2⁻¹ : ℝ≥0∞)
end Count2

open WittAuxiliary.Count2 in
theorem count2 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ p : ℕ, 0 < p → ∀ T : ℕ,
    (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
      (q : ℝ≥0∞) * (∑ i : Fin n, mass2 (m := m) x (linearSlotWeight p) (fun a => a.wt (copyWeight p i) < l * T)
        + ∑ i : Fin n, mass2 (m := m) x (linearSlotWeight p) (fun a => (l + c) * T < a.wt (copyWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass2 (m := m) x (tailSlotWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0)))
      < mass2 (n := n) (m := m) x (linearSlotWeight p) (fun _ => True) := by
  obtain ⟨k, hk⟩ : ∃ k, 10 * n * q ≤ 2 ^ k := ⟨_, (Nat.lt_two_pow_self (n := 10 * n * q)).le⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k + (k + 2) * n + 1 := ⟨_, rfl⟩
  refine ⟨k + 1 + 2 * r, fun l => ?_⟩
  obtain ⟨h, hLeTwoH, hTwoHLe⟩ : ∃ h, l + k ≤ 2 * h ∧ 2 * h ≤ l + k + 1 :=
    ⟨(l + k + 1) / 2, by omega, by omega⟩
  have h4 : 4 ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 ^ h :=
    ⟨4 ^ h - 1, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))⟩
  have hlk : 2 ^ (l + k) ≤ m + 1 := by rw [hm, h4]; exact Nat.pow_le_pow_right (by norm_num) hLeTwoH
  have hmn : (m + 1) ^ n ≤ 2 ^ (l * n + (k + 1) * n) := by
    rw [hm, h4, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨m, fun p hp T hT => ?_⟩
  have hTPos : 0 < T := lt_of_lt_of_le (Nat.mul_pos (by positivity) (pow_pos hp _)) hT
  obtain ⟨z, hz⟩ : ∃ z : ℝ≥0∞, z ^ (2 * T) = 2⁻¹ := ⟨2⁻¹ ^ ((1 : ℝ) / (2 * T : ℕ)), by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by exact_mod_cast (by omega : 2 * T ≠ 0)), ENNReal.rpow_one]⟩
  have hZSqPow : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul, hz]
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) (UnitDisk.lt_one_of_pow_eq_half hz) two_ne_zero
  have hzNeZero : z ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact absurd hz.symm (by simp)
  obtain ⟨hF0, hMassBound⟩ := mass_ne_zero_ne_top (n := n) (m := m) hp hx1
  set F := mass2 (n := n) (m := m) (z ^ 2) (linearSlotWeight p) (fun _ => True)
  refine ⟨z ^ 2, pos_iff_ne_zero.2 (pow_ne_zero 2 hzNeZero), hx1, ?_⟩
  have hkLeR : k ≤ r := by omega
  have hSlotMassBound2 : ∀ i : Fin n,
      2 ^ k * mass2 (m := m) (z ^ 2) (linearSlotWeight p) (fun a => a.wt (copyWeight p i) < l * T) ≤ 2 * F :=
    fun i => field_point_ext_of_base_change l <| le_trans
      (by rw [← mul_assoc, ← pow_add]; gcongr; exact_mod_cast hlk.trans (Nat.le_succ _))
      ((scaled_mass_bound_of_pow_eq_half (l := l) hp hZSqPow hT i).trans_eq (by ring))
  have hSlotMassBound : ∀ i : Fin n, 2 ^ k * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
      (fun a => (l + (k + 1 + 2 * r)) * T < a.wt (copyWeight p i)) ≤ 2 * F :=
    fun i => field_point_ext_of_base_change h <| le_trans
      (by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_right (mul_le_mul' (pow_le_pow_right₀ one_le_two hkLeR)
          (mass_mono _ _ fun a ha => lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) ha)) _)
      ((two_pow_mul_mass_bound (u := h + r) (h := h) hp hz hm.le i).trans_eq (by ring))
  have hTermBound : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ n * 2 ^ k *
               mass2 (m := m) (z ^ 2) (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
                  (l + (k + 1 + 2 * r)) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0)) ≤
      (2⁻¹) ^ (∑ i, e i) * F := by
    intro e i0
    set s := ∑ i, e i
    have key : 2 ^ s * (2 ^ n * 2 ^ k *
          mass2 (m := m) (z ^ 2) (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (copyTailWeight p i0))) ≤ F := by
      refine field_point_ext_of_base_change (h + l * n + (k + 1) * n + 1) ?_
      calc _ = 2 ^ (h + r + s) * 2 ^ (l * n) *
          mass2 (m := m) (z ^ 2) (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (copyTailWeight p i0)) := by
            rw [hr]; ring
        _ ≤ 2 ^ (h + r + s) * 2 ^ (l * n) *
          mass2 (m := m) (z ^ 2) (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             2 * (h + r + s) * T < a.wt (copyTailWeight p i0)) :=
            mul_le_mul_right (mass_mono _ _ fun a ha => ⟨ha.1, lt_of_le_of_lt (by
              have := Nat.mul_le_mul_right T hTwoHLe; nlinarith) ha.2⟩) _
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := pole_mass_bound hp hz hm.le i0
        _ ≤ 2 * 2 ^ h * 2 ^ (l * n + (k + 1) * n) * F :=
            mul_le_mul_left (mul_le_mul_right (by exact_mod_cast hmn) _) _
        _ = _ := by ring
    calc _ = (2⁻¹) ^ s * (2 ^ s * (2 ^ n * 2 ^ k *
          mass2 (m := m) (z ^ 2) (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (copyTailWeight p i0)))) := by
          rw [← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (by positivity)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
      _ ≤ _ := mul_le_mul_right key _
  have hSumBound : 2 ^ k * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
               mass2 (m := m) (z ^ 2) (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
                  (l + (k + 1 + 2 * r)) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0)) ≤ n * F := by
    refine field_point_ext_of_base_change n ?_
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    calc _ ≤ ∑' e : Fin n → ℕ, ∑ idx13 : Fin n, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) * F :=
          ENNReal.tsum_le_tsum fun e => by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i0 _ => hTermBound e i0
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_half_pow_sum]
          ring
  have hSumLe : ∀ f : Fin n → ℝ≥0∞, (∀ i, 2 ^ k * f i ≤ 2 * F) → 2 ^ k * ∑ i, f i ≤ n * (2 * F) :=
    fun f hf => by
      simpa [Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hf i
  have fin : ∀ S1 WeightedMaximum ReducedBoundProperties : ℝ≥0∞, 2 ^ k * S1 ≤ n * (2 * F) → 2 ^ k * WeightedMaximum ≤ n * (2 * F) →
      2 ^ k * ReducedBoundProperties ≤ n * F → (q : ℝ≥0∞) * (S1 + WeightedMaximum + ReducedBoundProperties) < F := by
    intro S1 WeightedMaximum ReducedBoundProperties h1 h2 h3
    have hS : 2 * ((q : ℝ≥0∞) * (S1 + WeightedMaximum + ReducedBoundProperties)) ≤ F := field_point_ext_of_base_change k <| by
      calc _ = 2 * q * (2 ^ k * S1 + 2 ^ k * WeightedMaximum + 2 ^ k * ReducedBoundProperties) := by ring
        _ ≤ 2 * q * (n * (2 * F) + n * (2 * F) + n * F) := by gcongr
        _ = ((10 * n * q : ℕ) : ℝ≥0∞) * F := by push_cast; ring
        _ ≤ _ := by gcongr; exact_mod_cast hk
    exact ((ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2
      (by rwa [mul_comm])).trans_lt (ENNReal.half_lt_self hF0 hMassBound)
  exact fin _ _ _ (hSumLe _ hSlotMassBound2) (hSumLe _ hSlotMassBound) hSumBound
end WittAuxiliary
