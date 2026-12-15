/- Reading edition
Shows that multiplying torsion series coefficients by 12p and coefficients of their
differences by p² places them in the cyclotomic integer ring.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart2
public import P.Consequences.F.FrickeAndKroneckerPropertyStatements

@[expose] public section

namespace ArithmeticResults.recursiveStep

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact (1 < p)]

private theorem root_of_unity_is_primitive3 : IsPrimitiveRoot (rootOfUnity p) p := by
  have hp : p ≠ 0 := (level_bounds_of_one_lt p).ne_zero
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one] at h
  rw [rootOfUnity, h]
  convert Complex.isPrimitiveRoot_exp p hp using 2
  ring

private theorem root_of_unity_mem_cyclotomic_integers2 : rootOfUnity p ∈ cyclotomicIntegers p := by
  unfold cyclotomicIntegers rootOfUnity
  exact Subring.subset_closure rfl

private theorem primitive_root_mem_of_order_dvd_level {μ : ℂ} {m : ℕ} (hμ : IsPrimitiveRoot μ m) (hm : m ∣ p) :
    μ ∈ cyclotomicIntegers p := by
  have h1 : μ ^ p = 1 := by
    obtain ⟨c, hc⟩ := hm
    rw [hc, pow_mul, hμ.pow_eq_one, one_pow]
  obtain ⟨i, -, rfl⟩ := root_of_unity_is_primitive3.eq_pow_of_pow_eq_one h1
  exact Subring.pow_mem _ root_of_unity_mem_cyclotomic_integers2 i

private theorem inv_root_pow_mem_cyclotomic_integers (m : ℕ) : (rootOfUnity p ^ m)⁻¹ ∈ cyclotomicIntegers p := by
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (level_bounds_of_one_lt p).pos
  rw [inv_eq_of_mul_eq_one_right (b := rootOfUnity p ^ (p * m - m))]
  · exact Subring.pow_mem _ root_of_unity_mem_cyclotomic_integers2 _
  · rw [pow_mul_pow_sub _ hle, pow_mul, root_of_unity_is_primitive3.pow_eq_one, one_pow]

private theorem exists_primitive_order_inv_root_pow {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) (h1 : (v 1).val = 0) :
    ∃ m : ℕ, 1 < m ∧ m ∣ p ∧ IsPrimitiveRoot (rootOfUnity p ^ (v 0).val)⁻¹ m := by
  have hp0 : p ≠ 0 := (level_bounds_of_one_lt p).ne_zero
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply hWitness
    funext i
    fin_cases i
    · simpa using h0
    · simpa using (ZMod.val_eq_zero _).1 h1
  have hm : (v 0).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hlt : (v 0).val < p := ZMod.val_lt _
  have hg : p.gcd (v 0).val ≠ 0 := Nat.gcd_ne_zero_left hp0
  have hprim := (root_of_unity_is_primitive3 (p := p)).pow_div_gcd (v 0).val hg
  refine ⟨p / p.gcd (v 0).val, ?_, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _), hprim.inv⟩
  have hNeZero : p / p.gcd (v 0).val ≠ 0 := by
    intro h
    rcases Nat.div_eq_zero_iff.1 h with h | h
    · exact hg h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) (Nat.gcd_dvd_left _ _)) (not_le.2 h)
  have hne1 : p / p.gcd (v 0).val ≠ 1 := by
    intro h
    rw [h, IsPrimitiveRoot.one_right_iff] at hprim
    have hd := (root_of_unity_is_primitive3 (p := p)).pow_eq_one_iff_dvd (v 0).val |>.1 hprim
    exact hm (Nat.eq_zero_of_dvd_of_lt hd hlt)
  exact Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hNeZero, hne1⟩

private theorem order_mul_root_fraction_mem {R : Subring ℂ} {w : ℂ} {m : ℕ} (hw : IsPrimitiveRoot w m)
    (hm : 2 < m) (hR : w ∈ R) : (m : ℂ) * (w / (1 - w) ^ 2) ∈ R := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 (hw.ne_one (by omega)).symm
  have h := (show IsPrimitiveRoot w ((j + 2) + 1) from hw).prod_one_sub_pow_eq_order
  rw [Finset.prod_range_succ, Finset.prod_range_succ'] at h
  have e : w ^ (j + 3) = 1 := hw.pow_eq_one
  set P := ∏ k ∈ Finset.range j, (1 - w ^ (k + 1 + 1)) with hP
  have key : ((j + 3 : ℕ) : ℂ) * (w / (1 - w) ^ 2) = -P := by
    rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hw1)]
    push_cast at h ⊢
    linear_combination (-w) * h - P * (1 - w) * e
  rw [key]
  exact R.neg_mem (R.prod_mem fun k _ => R.sub_mem R.one_mem (R.pow_mem hR _))

private theorem twelve_mul_level_mul_root_fraction_mem {w : ℂ} {m : ℕ} (hw : IsPrimitiveRoot w m)
    (h1 : 1 < m) (hmp : m ∣ p) (hR : w ∈ cyclotomicIntegers p) :
    (12 * p : ℂ) * (w / (1 - w) ^ 2) ∈ cyclotomicIntegers p := by
  obtain ⟨c, hc⟩ := hmp
  rcases Nat.lt_or_ge 2 m with h2 | h2
  · have e : (12 * p : ℂ) * (w / (1 - w) ^ 2) = (12 * c : ℕ) * ((m : ℂ) * (w / (1 - w) ^ 2)) := by
      rw [hc]; push_cast; ring
    rw [e]
    exact Subring.mul_mem _ (natCast_mem _ _) (order_mul_root_fraction_mem hw h2 hR)
  · obtain rfl : m = 2 := by omega
    rw [hw.eq_neg_one_of_two_right]
    have e : (12 * p : ℂ) * (-1 / (1 - -1) ^ 2) = -((3 * p : ℕ) : ℂ) := by push_cast; ring
    rw [e]
    exact Subring.neg_mem _ (natCast_mem _ _)

private theorem level_sq_mul_root_div_sub_sq_mem {w : ℂ} {m : ℕ} (hw : IsPrimitiveRoot w m)
    (h1 : 1 < m) (hmp : m ∣ p) (hR : w ∈ cyclotomicIntegers p) :
    (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) ∈ cyclotomicIntegers p := by
  obtain ⟨c, hc⟩ := hmp
  rcases Nat.lt_or_ge 2 m with h2 | h2
  · have e : (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) = (c * p : ℕ) * ((m : ℂ) * (w / (1 - w) ^ 2)) := by
      rw [hc]; push_cast; ring
    rw [e]
    exact Subring.mul_mem _ (natCast_mem _ _) (order_mul_root_fraction_mem hw h2 hR)
  · obtain rfl : m = 2 := by omega
    rw [hw.eq_neg_one_of_two_right]
    have e : (p : ℂ) ^ 2 * (-1 / (1 - -1) ^ 2) = -((c * c : ℕ) : ℂ) := by rw [hc]; push_cast; ring
    rw [e]
    exact Subring.neg_mem _ (natCast_mem _ _)

omit [Fact (1 < p)] in
private theorem wp_series_coeff_sub_constant_mem {R : Subring ℂ} (a N : ℕ) {w : ℂ} (hw : w ∈ R)
    (hw' : w⁻¹ ∈ R) :
    PowerSeries.coeff N (torsionCoordinateSeries p a w) -
      (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) else 0) ∈ R := by
  simp only [torsionCoordinateSeries, PowerSeries.coeff_mk]
  rw [add_assoc, add_sub_cancel_left]
  refine R.add_mem ?_ (R.sum_mem fun n _ => R.sum_mem fun k _ => R.mul_mem (natCast_mem R k) ?_)
  · split_ifs
    · exact R.mul_mem (natCast_mem R _) (R.pow_mem hw _)
    · exact R.zero_mem
  · have h2 : (2 : ℂ) ∈ R := by exact_mod_cast natCast_mem R 2
    refine R.sub_mem (R.add_mem ?_ ?_) ?_ <;> split_ifs <;>
      first | exact R.pow_mem hw _ | exact R.pow_mem hw' _ | exact h2 | exact R.zero_mem

private theorem inv_inv_root_pow_mem_cyclotomic_integers (m : ℕ) : (rootOfUnity p ^ m)⁻¹⁻¹ ∈ cyclotomicIntegers p := by
  rw [inv_inv]
  exact Subring.pow_mem _ root_of_unity_mem_cyclotomic_integers2 _

private theorem mul_mem_of_sub_mem_of_mul_mem {R : Subring ℂ} {k x c : ℂ} (hk : k ∈ R) (hx : x - c ∈ R)
    (hc : k * c ∈ R) : k * x ∈ R := by
  have e : k * x = k * (x - c) + k * c := by ring
  rw [e]
  exact R.add_mem (R.mul_mem hk hx) hc

theorem twelve_p_mul_coeff_mem (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (hWitness : v ≠ 0)
    (N : ℕ) : (12 * p : ℂ) * PowerSeries.coeff N (torsionVectorSeries p v) ∈ cyclotomicIntegers p := by
  unfold torsionVectorSeries
  have hk : (12 * p : ℂ) ∈ cyclotomicIntegers p := by
    exact_mod_cast natCast_mem (cyclotomicIntegers p) (12 * p)
  refine mul_mem_of_sub_mem_of_mul_mem hk
    (wp_series_coeff_sub_constant_mem (v 1).val N (inv_root_pow_mem_cyclotomic_integers (v 0).val)
        (inv_inv_root_pow_mem_cyclotomic_integers (v 0).val)) ?_
  split_ifs with hN ha
  · obtain ⟨m, hm1, hmp, hprim⟩ := exists_primitive_order_inv_root_pow hWitness ha
    rw [mul_add]
    refine Subring.add_mem _ ?_ (twelve_mul_level_mul_root_fraction_mem hprim hm1 hmp (inv_root_pow_mem_cyclotomic_integers _))
    have e : (12 * p : ℂ) * (1 / 12) = p := by ring
    rw [e]
    exact natCast_mem (cyclotomicIntegers p) p
  · have e : (12 * p : ℂ) * (1 / 12 + 0) = p := by ring
    rw [e]
    exact natCast_mem (cyclotomicIntegers p) p
  · rw [mul_zero]
    exact Subring.zero_mem _

private theorem mul_wp_diff_coeff_mem_of_root_bound {k : ℂ} (hk : k ∈ cyclotomicIntegers p)
    (hUpperEstimate : ∀ (w : ℂ) (m : ℕ), IsPrimitiveRoot w m → 1 < m → m ∣ p → w ∈ cyclotomicIntegers p →
      k * (w / (1 - w) ^ 2) ∈ cyclotomicIntegers p)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    k * PowerSeries.coeff N (torsionVectorSeries p a - torsionVectorSeries p b) ∈ cyclotomicIntegers p := by
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 → k * (PowerSeries.coeff N (torsionVectorSeries p v) -
      (if N = 0 then 1 / 12 else 0)) ∈ cyclotomicIntegers p := by
    intro v hWitness
    unfold torsionVectorSeries
    have e : k * (PowerSeries.coeff N (torsionCoordinateSeries p (v 1).val (rootOfUnity p ^ (v 0).val)⁻¹) -
        (if N = 0 then 1 / 12 else 0)) =
        k * (PowerSeries.coeff N (torsionCoordinateSeries p (v 1).val (rootOfUnity p ^ (v 0).val)⁻¹) -
          (if N = 0 then 1 / 12 + (if (v 1).val = 0 then (rootOfUnity p ^ (v 0).val)⁻¹ /
            (1 - (rootOfUnity p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0)) +
        k * ((if N = 0 then 1 / 12 + (if (v 1).val = 0 then (rootOfUnity p ^ (v 0).val)⁻¹ /
            (1 - (rootOfUnity p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0) -
          (if N = 0 then 1 / 12 else 0)) := by ring
    rw [e]
    refine Subring.add_mem _ (Subring.mul_mem _ hk
      (wp_series_coeff_sub_constant_mem (v 1).val N (inv_root_pow_mem_cyclotomic_integers (v 0).val)
          (inv_inv_root_pow_mem_cyclotomic_integers (v 0).val))) ?_
    split_ifs with hN h1
    · rw [add_sub_cancel_left]
      obtain ⟨m, hm1, hmp, hprim⟩ := exists_primitive_order_inv_root_pow hWitness h1
      exact hUpperEstimate _ m hprim hm1 hmp (inv_root_pow_mem_cyclotomic_integers _)
    · rw [add_zero, sub_self, mul_zero]
      exact Subring.zero_mem _
    · rw [sub_self, mul_zero]
      exact Subring.zero_mem _
  have e : k * PowerSeries.coeff N (torsionVectorSeries p a - torsionVectorSeries p b) =
      k * (PowerSeries.coeff N (torsionVectorSeries p a) - (if N = 0 then 1 / 12 else 0)) -
        k * (PowerSeries.coeff N (torsionVectorSeries p b) - (if N = 0 then 1 / 12 else 0)) := by
    rw [map_sub]
    ring
  rw [e]
  exact Subring.sub_mem _ (key a ha) (key b hb)

theorem level_sq_mul_wp_diff_coeff_mem (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (N : ℕ) :
    (p : ℂ) ^ 2 * PowerSeries.coeff N (torsionVectorSeries p a - torsionVectorSeries p b) ∈
      cyclotomicIntegers p :=
  mul_wp_diff_coeff_mem_of_root_bound (Subring.pow_mem _ (natCast_mem (cyclotomicIntegers p) p) 2)
    (fun _ _ hw hm1 hmp hR => level_sq_mul_root_div_sub_sq_mem hw hm1 hmp hR) a b ha hb N

end ArithmeticResults.recursiveStep
