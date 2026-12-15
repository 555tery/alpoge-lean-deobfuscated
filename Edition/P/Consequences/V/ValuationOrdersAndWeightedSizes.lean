/- Reading edition
Establishes arithmetic and sum rules for valuation orders, proves symmetry and the
triangle inequality for quotient sizes, and bounds weighted tuple sums over finite covers.
-/

module
public import P.Consequences.W.WeightedZeroSumsAndValuationData

@[expose] public section

noncomputable section
namespace ArithmeticResults.TorusEigenfunctions
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem order_mul7 (hx : x ≠ 0) (hy : y ≠ 0) : valuationOrder2 v (x * y) = valuationOrder2 v x + valuationOrder2 v y := by
  rw [valuationOrder2, valuationOrder2, valuationOrder2, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem valuation_order_inv (x : K) : valuationOrder2 v x⁻¹ = -valuationOrder2 v x := by rw [valuationOrder2,
    valuationOrder2, map_inv₀, WithZero.log_inv]

theorem valuation_order_div (hx : x ≠ 0) (hy : y ≠ 0) : valuationOrder2 v (x / y) = valuationOrder2 v x - valuationOrder2 v y := by
  rw [div_eq_mul_inv, order_mul7 v hx (inv_ne_zero hy), valuation_order_inv, sub_eq_add_neg]

theorem valuation_order_neg (x : K) : valuationOrder2 v (-x) = valuationOrder2 v x := by rw [valuationOrder2, valuationOrder2, v.map_neg]

theorem le_valuation_order_iff (hx : x ≠ 0) (m : ℤ) : m ≤ valuationOrder2 v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [valuationOrder2, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem valuation_order_eq_zero_iff (hx : x ≠ 0) : valuationOrder2 v x = 0 ↔ v x = 1 := by
  rw [valuationOrder2, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem le_valuation_order_sum {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ valuationOrder2 v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ valuationOrder2 v (∑ i ∈ s, z i) := by
  refine (le_valuation_order_iff v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (le_valuation_order_iff v hz m).1 (h i hi hz)

theorem valuation_order_add_of_lt (hx : x ≠ 0) (hy : y ≠ 0) (h : valuationOrder2 v x < valuationOrder2 v y) : x + y ≠ 0 ∧
    valuationOrder2 v (x + y) = valuationOrder2 v x := by
  have hWitness : v y < v x := by
    rw [valuationOrder2, valuationOrder2, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left hWitness
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [valuationOrder2, valuationOrder2, this]⟩

theorem local_pair_score_nonneg (t t' : K) : 0 ≤ localPairScore v t t' := le_max_left _ _

end Order

namespace ValuationData
variable {K : Type} [Field K] (X : ValuationData K) {u u' u'' : K}

theorem ne_zero_of_mem_gamma (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.mulFrobeniusEqOne u h)

theorem frobenius_lift_eq_inv (h : u ∈ X.Γ) : X.unitPairEndomorphism u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.mulFrobeniusEqOne u h)

theorem size_nonneg (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem size_div_eq_sum_abs_sub (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|valuationOrder2 (X.val p) u - valuationOrder2 (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, valuation_order_div _ h h']

theorem size_div_comm (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.size_div_eq_sum_abs_sub h h', X.size_div_eq_sum_abs_sub h' h, abs_sub_comm]

theorem size_div_triangle (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.size_div_eq_sum_abs_sub h h'', X.size_div_eq_sum_abs_sub h h', X.size_div_eq_sum_abs_sub h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem size_le_total_size {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.tupleSize z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.size_nonneg _) (mem_univ i)

end ValuationData

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem total_mass_nonneg (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ totalMass b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem total_mass_eq_sum_over_values (b : ι → K → ℝ) (Y : Finset K) : totalMass b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem IsNormalizedWeightFamily.total_mass_le_card {A : Finset K} (h : IsNormalizedWeightFamily A b) :
    totalMass b A ≤ Fintype.card ι := by
  simpa [totalMass] using sum_le_card_nsmul univ (fun i => mass2 (b i) A) 1 fun i _ => (h i).2

theorem tuple_weight_le_sum_of_cover {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : productWeightSum b Z ≤ ∑ k ∈ s, productWeightSum b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc productWeightSum b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, productWeightSum b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end ArithmeticResults.TorusEigenfunctions
