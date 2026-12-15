/- Reading edition
Establishes inequalities controlling height parameters, small values, and powers using
explicit polynomial expressions and factorials of iterated powers.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.HeightParameterEstimates

theorem height_parameter_bounds_of_scale_le {c κ G N d t ω Z U : ℝ} (c1 : 1 ≤ c) (hκ : 10 * c ^ 3 ≤ κ) (hGGe2 : 4 ≤ G) (hNPos4 : 1 ≤ N) (d1 : 1 ≤ d) (t0 : 0 ≤ t) (hDataZ : Z = 16 * c ^ 2 * G ^ 2 * N ^ 2 * d ^ 3)
    (hU : U = 2 * c ^ 2 * (G * ω + 1)) (h : Z * (t + 1) ≤ G * ω) : d + 2 * d ^ 3 * (U / Z) ≤ ω ∧ G * (N ^ 2 * t) ≤ ω ∧ 4 * (N ^ 2 * t) ≤ ω ∧ ω + U + c * (t + U) ≤ κ * (G * ω) ∧
      c * (c * (G * ω / κ + 1) + 1) < G * ω := by
  have hG7 : 0 < G := by linarith
  have c2 : 1 ≤ c ^ 2 := one_le_pow₀ c1
  have finiteness_branch_of_auxiliary_results : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ c1 (by norm_num)
  have cc : c ≤ c ^ 2 := le_self_pow₀ c1 two_ne_zero
  have N2 : 1 ≤ N ^ 2 := one_le_pow₀ hNPos4
  have d3 : d ≤ d ^ 3 := le_self_pow₀ d1 three_ne_zero
  have w : 16 * c ^ 2 * G * N ^ 2 * d ^ 3 * (t + 1) ≤ ω := le_of_mul_le_mul_left (by rw [hDataZ] at h; linarith) hG7
  have hWidthBound : 16 * 1 * G * N ^ 2 * 1 * (t + 0) ≤ ω := le_trans (by gcongr <;> linarith) w
  have two_mul_dist_le_of_geodesics : 16 * 1 * 1 * 1 * d * (0 + 1) ≤ ω := le_trans (by gcongr; linarith) w
  have hMul7 : 16 * c ^ 2 * 1 * 1 * 1 * (0 + 1) ≤ ω := le_trans (by gcongr <;> linarith) w
  have hScaleLe4 : 16 * 1 * 1 * 1 * 1 * (t + 0) ≤ ω := le_trans (by gcongr <;> linarith) w
  have p : 0 ≤ N ^ 2 * t := by positivity
  have p' := mul_le_mul_of_nonneg_right hGGe2 p
  obtain ⟨V, hV⟩ : ∃ V, G * ω = V := ⟨_, rfl⟩
  have v : ω ≤ V := hV ▸ le_mul_of_one_le_left (by linarith) (by linarith)
  have hVNonneg3 : 0 ≤ V := by linarith
  have u : U ≤ 4 * (c ^ 2 * V) := by rw [hU, hV]; nlinarith
  have a : 2 * d ^ 3 * (U / Z) ≤ ω / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by rw [hDataZ]; positivity)]
    calc _ ≤ 2 * d ^ 3 * (4 * (c ^ 2 * V)) * 1 * 1 := by rw [mul_one, mul_one]; gcongr
      _ ≤ 2 * d ^ 3 * (4 * (c ^ 2 * V)) * G * N ^ 2 := by gcongr; linarith
      _ = _ := by rw [hDataZ, ← hV]; ring
  have b1 := mul_le_mul_of_nonneg_right c2 hVNonneg3
  have b2 := mul_le_mul_of_nonneg_right finiteness_branch_of_auxiliary_results hVNonneg3
  have first_index_card_le_two_pow_T := mul_le_mul_of_nonneg_right cc hVNonneg3
  have first_construction_cost_le_size := mul_le_mul_of_nonneg_right hκ hVNonneg3
  have first_size_le_two_pow_T : c * (t + U) ≤ c * (V + 4 * (c ^ 2 * V)) := by gcongr; linarith
  have hFirstBound : c ^ 2 * (V / κ) ≤ V / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  rw [hV]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem small {Z c d t V : ℝ} {E e : ℕ} (c1 : 1 ≤ c) (hc : 7 * c ^ 2 ≤ Z) (hd : d ≤ Z) (hENe3 : E ≠ 0) (he : e ≤ E) (t0 : 0 ≤ t) (h : V ≤ Z ^ E * (t + 1))
    (l : d + 2 * c ^ 2 * (V + 1) ≤ Z ^ (E + 1) → 1 ≤ (Z ^ (E + 1)) ^ e * t) : 1 ≤ Z ^ (E + 1) ^ 2 * t ∧ V ≤ Z ^ (E + 1) ^ 2 * t := by
  have c2 : 1 ≤ c ^ 2 := one_le_pow₀ c1
  have TraceOrthogonalAndProjectionBounds : 1 ≤ Z := by linarith
  have a := le_self_pow₀ TraceOrthogonalAndProjectionBounds hENe3
  have p : 1 ≤ (Z ^ (E + 1)) ^ E := one_le_pow₀ (one_le_pow₀ TraceOrthogonalAndProjectionBounds)
  have q : 1 ≤ (Z ^ (E + 1)) ^ E * t := (le_total 1 t).elim (one_le_mul_of_one_le_of_one_le p) fun t1 => (l (by
    have b : V + 1 ≤ 3 * Z ^ E := by nlinarith
    rw [pow_succ Z]
    nlinarith [mul_le_mul_of_nonneg_left b (zero_le_one.trans c2), mul_le_mul_of_nonneg_left hc (show 0 ≤ Z ^ E by positivity)])).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ TraceOrthogonalAndProjectionBounds) he) t0)
  have r : t + 1 ≤ Z * ((Z ^ (E + 1)) ^ E * t) := by nlinarith [le_mul_of_one_le_left t0 p]
  have s : Z ^ E * (t + 1) ≤ Z ^ (E + 1) ^ 2 * t := (mul_le_mul_of_nonneg_left r (by positivity)).trans_eq (by ring)
  exact ⟨(one_le_mul_of_one_le_of_one_le (TraceOrthogonalAndProjectionBounds.trans a) (by linarith)).trans s, h.trans s⟩

theorem pow_le_tower_factorial_of_le_sq {x n : ℕ} (h : 2 ≤ x) (hn : n ≤ x ^ 2) : x ^ n ≤ (x ^ x ^ x ^ x ^ x).factorial :=
  have p : 0 < x := by omega
  (Nat.pow_le_pow_right p (hn.trans (Nat.pow_le_pow_right p (h.trans (Nat.le_self_pow (pow_pos p _).ne' x))))).trans (Nat.self_le_factorial _)

theorem parameter_bounds_of_tower_factorial_le {c G R E d W : ℕ} (c1 : 1 ≤ c) (hRGe2 : 1 ≤ R) (d1 : 1 ≤ d) (hGGe : 16 ≤ G) (hc : c ≤ G) (hR : R ≤ G) (hE : E + 1 ≤ G) (hW : (G ^ G ^ G ^ G ^ G).factorial ≤ W) :
    let Z := 16 * c ^ 2 * G ^ 2 * (R ^ (2 * G)) ^ 2 * d ^ 3; d + 1 ≤ Z ∧ 7 * c ^ 2 ≤ Z ∧ Z ^ (E + 1) ^ 2 ≤ (2 * d) ^ W := by
  have hNPos4 : 1 ≤ R ^ (2 * G) := Nat.one_le_pow _ _ hRGe2
  have d3 : d ≤ d ^ 3 := Nat.le_self_pow three_ne_zero d
  obtain ⟨A, hA⟩ : ∃ A, 16 * c ^ 2 * G ^ 2 * (R ^ (2 * G)) ^ 2 = A := ⟨_, rfl⟩
  have a : 16 * c ^ 2 * 1 ^ 2 * 1 ^ 2 ≤ A := hA ▸ by gcongr; omega
  have c2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ c1
  have b : A * (E + 1) ^ 2 ≤ W := calc
    _ ≤ G * G ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * G ^ 2 := hA ▸ by gcongr
    _ = G ^ (4 * G + 7) := by ring
    _ ≤ _ := (pow_le_tower_factorial_of_le_sq (by omega) (by nlinarith)).trans hW
  rw [hA]
  refine ⟨by nlinarith, by nlinarith, le_trans (Nat.pow_le_pow_left ?_ _) ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) b))⟩
  rw [mul_pow]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right d1 (by omega))

theorem toTensor2 {c : ℕ} (h : 10 ≤ c) : 10 * c ^ 3 ≤ (c ^ c ^ c ^ c ^ c).factorial :=
  ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ' c 3).symm).trans (pow_le_tower_factorial_of_le_sq (by omega) (by nlinarith))

theorem sq_monomial_count_le_pow_sq {e n G : ℕ} (h : 3 ≤ G) (he : e ≤ G) (hn : n ≤ G) : (((2 * e + 1) ^ n * (2 * 0 + 1) ^ n : ℕ) : ℝ) ^ 2 ≤ ((G : ℝ) ^ (2 * G)) ^ 2 := by
  have a : (2 * e + 1) ^ n * (2 * 0 + 1) ^ n ≤ G ^ (2 * G) := by
    rw [mul_zero, zero_add, one_pow, mul_one, pow_mul]
    exact (Nat.pow_le_pow_left (by nlinarith) n).trans (Nat.pow_le_pow_right (by positivity) hn)
  exact_mod_cast Nat.pow_le_pow_left a 2

theorem scaled_height_and_value_bounds {c w H V : ℝ} (c1 : 1 ≤ c) (hw : w ≤ c) (hVNonneg3 : 0 ≤ V) (h : H ≤ w * (V + 1)) : c * (H + 1) ≤ 2 * c ^ 2 * (V + 1) ∧ 1 ≤ 2 * c ^ 2 * (V + 1) ∧ V ≤ 2 * c ^ 2 * (V + 1) := by
  have a : H ≤ c * (V + 1) := h.trans (by gcongr)
  have b : V + 1 ≤ c * (V + 1) := le_mul_of_one_le_left (by linarith) c1
  have e : c * (V + 1) ≤ c * (c * (V + 1)) := le_mul_of_one_le_left (by linarith) c1
  have f : c * (H + 1) ≤ c * (c * (V + 1) + c * (V + 1)) := by gcongr; linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sq_mul_le_four_mul_of_one_or_two {q τ : ℝ} {m : ℕ} (hm : m ∈ ({1, 2} : Set ℕ)) (hTauNonneg11 : 0 ≤ τ) (h : q ≤ τ) : ((m : ℤ) : ℝ) ^ 2 * q ≤ 4 * τ := by
  rcases hm with rfl | rfl <;> push_cast <;> linarith

theorem indexWeight {f f₁ d : ℕ} {l Ω ω : ℝ} (h₁ : f₁ ≤ f) (h : f ≤ d) (hOmegaNonneg3 : 0 ≤ Ω) (hl : l ≤ 2 * f ^ 3 * Ω) (e : d + 2 * d ^ 3 * Ω ≤ ω) : f₁ + l ≤ ω :=
  le_trans (add_le_add (Nat.cast_le.2 (h₁.trans h)) (hl.trans (by gcongr))) e
end CanonicalHeights2.P.HeightParameterEstimates
