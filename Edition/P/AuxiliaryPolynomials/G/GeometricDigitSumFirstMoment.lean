/- Reading edition
Factors geometric sums over digit tuples to prove their normalizing sum is positive and
finite and their weighted mean is at least pᵐ times T Hₘ − 2pᵐ.
-/

import P.AuxiliaryPolynomials.W.WeightedExponentCountingEstimates

open scoped ENNReal BigOperators
open Finset

noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials

theorem tsum_prod_eq_prod_tsum (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℕ)).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => f j.succ), ENNReal.tsum_mul_right]

theorem inv_one_sub_eq_ofReal_inv {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  have hrNeTop : r ≠ ⊤ := ne_top_of_lt hr
  have h1 : r.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hr)
  rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hrNeTop]

theorem ofReal_div_one_sub_eq_mul_inv {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [inv_one_sub_eq_ofReal_inv hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem tsum_nat_mul_geometric {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have hrNeTop : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hr)
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hPowEq30 : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal hrNeTop]
  simp_rw [hPowEq30]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, inv_one_sub_eq_ofReal_inv hr,
    ← ENNReal.ofReal_toReal hrNeTop, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem tsum_coord_mul_prod_geometric {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  classical
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [tsum_prod_eq_prod_tsum n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases hWitness : v = j
    · subst hWitness
      simp [tsum_nat_mul_geometric (hr v)]
    · simp [hWitness, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem inv_sub_one_le_exp_ratio {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := by simpa using Real.exp_lt_exp.2 (show -x < 0 by linarith)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  nlinarith

theorem sum_succ_powers_le_two_mul_pow {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ p ^ m := by positivity
    nlinarith

theorem geometric_ratio_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : geometricRatio p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpos : (0 : ℝ) < T * p ^ m := by positivity
  have h : Real.exp (-1 / (T * p ^ m)) < 1 := by
    simpa using Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos)
  rw [geometricRatio, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h

theorem weightedMeanLowerBound : meanWeightEstimate := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpos : (0 : ℝ) < T * p ^ m := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = geometricRatio p m T := ⟨_, rfl⟩
  have hy1 : y < 1 := hy ▸ geometric_ratio_lt_one hp hT
  obtain ⟨r, hrDef⟩ : ∃ r : Fin m → ℝ≥0∞, r = fun j : Fin m => y ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
    ⟨_, rfl⟩
  have hr : ∀ j, r j < 1 := fun j => by
    rw [hrDef]
    exact pow_lt_one₀ zero_le hy1
      (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'
  have hr1 : ∀ j, (r j).toReal < 1 := fun j =>
    ENNReal.toReal_lt_of_lt_ofReal (by simpa using hr j)
  have hPowEq30 : ∀ α : Fin m → ℕ, y ^ tailLevelWeightedDegree p α = ∏ j, r j ^ α j := by
    intro α
    simp only [tailLevelWeightedDegree, hrDef, ← pow_mul, prod_pow_eq_pow_sum]
  have hProdEq : geometricWeightSum p m T = ∏ j, (1 - r j)⁻¹ := by
    simp only [geometricWeightSum, ← hy, hPowEq30]
    rw [tsum_prod_eq_prod_tsum m (fun j k => r j ^ k)]
    simp [ENNReal.tsum_geometric]
  have hTermEq : ∀ α : Fin m → ℕ, (tailSlotDegree p α : ℝ≥0∞) * y ^ tailLevelWeightedDegree p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, r v ^ α v) := by
    intro α
    rw [hPowEq30, tailSlotDegree, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hsum : ∑' α : Fin m → ℕ, (tailSlotDegree p α : ℝ≥0∞) * y ^ tailLevelWeightedDegree p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * (r j * (1 - r j)⁻¹) * ∏ v, (1 - r v)⁻¹ := by
    simp_rw [hTermEq]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.tsum_mul_left, tsum_coord_mul_prod_geometric r hr j]
    ring
  have hTermNonneg : ∀ j : Fin m, 0 ≤ (p : ℝ) ^ ((j : ℕ) + 1) * ((r j).toReal / (1 - (r j).toReal)) :=
    fun j => mul_nonneg (by positivity)
      (div_nonneg ENNReal.toReal_nonneg (by linarith [hr1 j]))
  have hρ : ∀ j : Fin m, (r j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
    intro j
    simp only [hrDef, hy, geometricRatio, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hj : ∀ j : Fin m, T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤
      (p : ℝ) ^ ((j : ℕ) + 1) * ((r j).toReal / (1 - (r j).toReal)) := by
    intro j
    have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
    have h := mul_le_mul_of_nonneg_left (inv_sub_one_le_exp_ratio hx0)
      (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
    rw [hρ j]
    refine le_of_eq_of_le ?_ h
    field_simp
  have hH : (harmonic m : ℝ) = ∑ i ∈ range m, ((i : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  have hG := sum_succ_powers_le_two_mul_pow (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  have e0 : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have e1 : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    rw [hH, mul_sum]
    simp [div_eq_mul_inv]
  refine ⟨?_, ?_, ∑ j : Fin m, (p : ℝ) ^ ((j : ℕ) + 1) * ((r j).toReal / (1 - (r j).toReal)),
    sum_nonneg fun j _ => hTermNonneg j, ?_, ?_⟩
  · rw [hProdEq]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [hProdEq]
    exact ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.2 (tsub_pos_of_lt (hr j)).ne'
  · have hle := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => hj j
    rw [e0, sum_sub_distrib, e1] at hle
    nlinarith
  · rw [← hy, hsum, hProdEq, ENNReal.ofReal_sum_of_nonneg fun j _ => hTermNonneg j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_div_one_sub_eq_mul_inv (hr j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end ArithmeticCore.AuxiliaryPolynomials
