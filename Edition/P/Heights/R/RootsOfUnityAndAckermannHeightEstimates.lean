/- Reading edition
Proves uniqueness of nearby roots of unity when the exponent has absolute value one and
combines logarithmic and Ackermann bounds into a final linear estimate.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.FieldPredicate

lemma roots_eq_of_dist_lt_one {F : Type} [Field F] (v : AbsoluteValue F ℝ) (hNonarch9 : IsNonarchimedean v) {n : ℕ} (hvNatEqOne : v n = 1) {ζ η : F}
    (hζ : ζ ^ n = 1) (hη : η ^ n = 1) (h : v ζ ≤ 1 → v (η - ζ) < 1) : η = ζ := by
  have n0 : n ≠ 0 := fun e => by
    rw [e, Nat.cast_zero, map_zero] at hvNatEqOne
    exact zero_ne_one hvNatEqOne
  have one : ∀ x : F, x ^ n = 1 → v x = 1 := fun x hx =>
    (pow_eq_one_iff_of_nonneg (v.nonneg x) n0).1 (by rw [← map_pow, hx, map_one])
  have z0 : ζ ≠ 0 := fun e => by
    rw [e, zero_pow n0] at hζ
    exact zero_ne_one hζ
  obtain ⟨u, rfl⟩ : ∃ u, η = u * ζ := ⟨η / ζ, (div_mul_cancel₀ η z0).symm⟩
  rw [mul_pow, hζ, mul_one] at hη
  have h1 := h (one ζ hζ).le
  rw [← sub_one_mul, map_mul, one ζ hζ, mul_one] at h1
  have h2 : ∀ k : ℕ, v (u ^ k - 1) < 1 := fun k => by
    induction k with
    | zero =>
      rw [pow_zero, sub_self, map_zero]
      exact one_pos
    | succ k ih =>
      rw [show u ^ (k + 1) - 1 = u * (u ^ k - 1) + (u - 1) by ring]
      refine (hNonarch9 _ _).trans_lt (max_lt ?_ h1)
      rwa [map_mul, one u hη, one_mul]
  have h3 : ∀ k : ℕ, v (∑ i ∈ Finset.range k, u ^ i - k) < 1 := fun k => by
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, Nat.cast_zero, sub_self, map_zero]
      exact one_pos
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (hNonarch9 _ _).trans_lt (max_lt ih (h2 k))
  rcases mul_eq_zero.1 ((mul_geom_sum u n).trans (sub_eq_zero.2 hη)) with e | e
  · rw [sub_eq_zero.1 e, one_mul]
  · have := h3 n
    rw [e, zero_sub, v.map_neg, hvNatEqOne] at this
    exact absurd this (lt_irrefl _)

lemma log_mul_prod_le_add_sum_log {α : Type} (S : Finset α) (f : α → ℕ) (h : ∀ a, 0 < f a) {M : ℕ} (hM : 0 < M) :
    Real.log ((M * ∏ a ∈ S, f a : ℕ) : ℝ) ≤ M + ∑ a ∈ S, Real.log (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one, Finset.sum_empty, add_zero]
    exact Real.log_le_self (Nat.cast_nonneg M)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_left_comm, Nat.cast_mul,
      Real.log_mul (Nat.cast_pos.2 (h a)).ne' (Nat.cast_pos.2 (Nat.mul_pos hM (Finset.prod_pos fun b _ => h b))).ne']
    linarith

lemma exists_aux_bound_of_ack_estimates {t : ℕ → ℕ → ℕ} (h1 : ∀ k k' R R', k ≤ k' → R ≤ R' → t k R ≤ t k' R') (h2 : ∀ k R, R + 65536 ≤ t k R)
    (h3 : ∀ k R x, x ≤ t k R → (x ^ x ^ x ^ x ^ x).factorial ≤ t (k + 1) R) (h5 : ∀ k ≤ 99, ∀ R, 0 < R → t k R ≤ ack 5 R)
    {g d D c δ : ℕ} (hgPos3 : 0 < g) (d0 : 0 < d) (hD : D ≤ t 1 g * d) (hc : c + δ + 5 ≤ ack 5 g) (ack_five_ack_five_le_ack_eight : ack 5 (ack 5 g) ≤ ack 8 g)
    (n1 : 9 * (1 + t 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g)
    (hAckBound2 : 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g) :
    ∃ Z : ℕ, 2 ≤ Z ∧ (2 * d) ^ ack 11 g ≤ Z ∧ (0 + 2 * d) ^ ack 8 g ≤ Z ∧ g ≤ Z ∧ D ≤ Z ^ 2 ∧ 4 * δ.factorial ≤ Z ∧
      c * δ + 6 ≤ Z ^ 2 ∧ t 1 (8 * g) ≤ Z ∧ 4 * Z ^ 33 + ack 31 g * Z ≤ (2 * d) ^ ack 32 g := by
  have hDoubleBound : g ≤ 8 * g := by omega
  have d2 : 1 < 2 * d := by omega
  have e0 : ∀ j ≤ 11, ack j g ≤ ack 11 (8 * g) := fun j h => le_trans (ack_mono_left g h) (ack_mono_right 11 hDoubleBound)
  have up : ∀ y ≤ ack 11 (8 * g), y ≤ (2 * d) ^ ack 11 (8 * g) := fun y h => h.trans (Nat.lt_pow_self d2).le
  have scale2 : ∀ y ≤ ack 11 (8 * g), (2 * d) ^ y ≤ (2 * d) ^ ack 11 (8 * g) := fun y h => Nat.pow_le_pow_right d2.le h
  have u1 := up _ (le_trans (h5 1 (by norm_num) _ (hgPos3.trans_le hDoubleBound)) (ack_mono_left (8 * g) (by norm_num : 5 ≤ 11)))
  have u0 := (h1 1 1 g (8 * g) le_rfl hDoubleBound).trans u1
  have hDist7 : 2 * d ≤ (2 * d) ^ ack 11 (8 * g) := Nat.le_self_pow (ack_pos _ _).ne' _
  have hRAux2 := up _ (hc.trans (e0 5 (by norm_num)))
  have f1 : 4 * δ.factorial ≤ (δ + 3 + 1).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
  have f2 : δ + 3 + 1 ≤ t 0 (ack 5 g) := le_trans (le_trans (by omega) hc) ((Nat.le_add_right _ _).trans (h2 0 _))
  have hCombined3 := up _ (f1.trans ((Nat.factorial_le (Nat.le_self_pow (Nat.pow_pos (Nat.succ_pos _)).ne' _)).trans ((h3 0 _ _ f2).trans
    ((h5 _ (by norm_num) _ (ack_pos 5 g)).trans (ack_five_ack_five_le_ack_eight.trans (e0 8 (by norm_num)))))))
  have t1 := h2 1 g
  have a1 : ((2 * d) ^ ack 11 (8 * g)) ^ 11 ≤ (2 * d) ^ ack 13 g := by
    rw [← pow_mul, mul_comm (ack 11 (8 * g))]
    exact Nat.pow_le_pow_right d2.le (le_trans (Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)) n1)
  have p1 := scale2 _ (e0 11 le_rfl)
  have p2 := scale2 _ (e0 8 (by norm_num))
  rw [zero_add]
  generalize (2 * d) ^ ack 11 (8 * g) = Z at u1 u0 hDist7 hRAux2 hCombined3 a1 p1 p2
  refine ⟨Z, le_trans d2 hDist7, p1, p2, le_trans ((Nat.le_add_right _ _).trans t1) u0, ?_, hCombined3, ?_, u1, le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left 4 ?_) (Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) Z).trans a1))) hAckBound2⟩
  · rw [sq]
    exact hD.trans (Nat.mul_le_mul u0 (le_trans (Nat.le_mul_of_pos_left d two_pos) hDist7))
  · refine le_trans ?_ (Nat.pow_le_pow_left hRAux2 2)
    rw [show (c + δ + 5) ^ 2 = c * δ + 6 + (c * c + δ * δ + c * δ + 10 * c + 10 * δ + 19) by ring]
    exact Nat.le_add_right _ _
  · rw [show Z ^ 33 = (Z ^ 11) ^ 3 by ring]
    exact Nat.pow_le_pow_left a1 3

lemma fin {Z a b g D M κ u B c : ℕ} {t σ logHeight6 ln discTerm hy : ℝ} (hTwoLeZ3 : 2 ≤ Z) (ha : a ≤ Z) (hc : c ≤ Z) (hg : g ≤ Z) (hD : D ≤ Z ^ 2) (hM : M ≤ Z)
    (hκ : κ ≤ Z ^ 2) (hu : u ≤ Z) (hB : 4 * Z ^ 33 + b * Z ≤ B) (t0 : 0 ≤ t) (a1 : 1 ≤ a * t) (hσ : σ ≤ c * (a * t + t + 1))
    (hN : logHeight6 ≤ M + σ) (hdc : discTerm ≤ 2 * D ^ 2 * logHeight6) (hy' : hy ≤ D * (a * t)) (hn : ln ≤ u * D ^ 12 * (1 + hy)) :
    a * t + b + g * (discTerm + κ * ln) ≤ B * t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hB) t0)
  have hZAux11 : (2 : ℝ) ≤ Z := by exact_mod_cast hTwoLeZ3
  have ha' : (a : ℝ) ≤ Z := Nat.cast_le.2 ha
  have hc' : (c : ℝ) ≤ Z := Nat.cast_le.2 hc
  have hg' : (g : ℝ) ≤ Z := Nat.cast_le.2 hg
  have hM' : (M : ℝ) ≤ Z := Nat.cast_le.2 hM
  have hu' : (u : ℝ) ≤ Z := Nat.cast_le.2 hu
  have hD' : (D : ℝ) ≤ Z ^ 2 := by exact_mod_cast hD
  have hκ' : (κ : ℝ) ≤ Z ^ 2 := by exact_mod_cast hκ
  have TraceOrthogonalAndProjectionBounds : (1 : ℝ) ≤ Z := one_le_two.trans hZAux11
  have e : ((4 * Z ^ 33 + b * Z : ℕ) : ℝ) * t = 4 * (Z ^ 2 * (Z ^ 30 * (Z * t))) + b * (Z * t) := by
    push_cast
    ring
  have h1 : a * t ≤ Z * t := mul_le_mul_of_nonneg_right ha' t0
  have h3 : t ≤ Z * t := le_mul_of_one_le_left t0 TraceOrthogonalAndProjectionBounds
  rw [e]
  generalize Z * t = h at h1 h3 ⊢
  have h2 : 1 ≤ h := a1.trans h1
  have h0 : 0 ≤ h := zero_le_one.trans h2
  have s0 : σ ≤ Z * (h + h + h) := hσ.trans (mul_le_mul hc' (by linarith) (by linarith) (Nat.cast_nonneg Z))
  have s1 : logHeight6 ≤ 4 * (Z * h) := by
    have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) Z) h2
    linarith
  have s2 : discTerm ≤ 2 * (Z ^ 2) ^ 2 * (4 * (Z * h)) :=
    hdc.trans ((mul_le_mul_of_nonneg_left s1 (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg D) hD' 2) zero_le_two) (by positivity)))
  have hSumEstimate3 : 1 + hy ≤ 2 * (Z ^ 2 * h) := by
    have hLeZPowMul := hy'.trans (mul_le_mul hD' h1 (zero_le_one.trans a1) (by positivity))
    have hZPowMulLe := one_le_mul_of_one_le_of_one_le (one_le_pow₀ TraceOrthogonalAndProjectionBounds : (1 : ℝ) ≤ Z ^ 2) h2
    linarith
  have hFrame6 : ln ≤ Z * (Z ^ 2) ^ 12 * (2 * (Z ^ 2 * h)) :=
    hn.trans ((mul_le_mul_of_nonneg_left hSumEstimate3 (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hu' (pow_le_pow_left₀ (Nat.cast_nonneg D) hD' 12) (by positivity) (Nat.cast_nonneg Z)) (by positivity)))
  have hFrame7 : κ * ln ≤ Z ^ 2 * (Z * (Z ^ 2) ^ 12 * (2 * (Z ^ 2 * h))) :=
    (mul_le_mul_of_nonneg_left hFrame6 (Nat.cast_nonneg κ)).trans (mul_le_mul_of_nonneg_right hκ' (by positivity))
  have hFrame8 := (mul_le_mul_of_nonneg_left (add_le_add s2 hFrame7) (Nat.cast_nonneg g)).trans (mul_le_mul_of_nonneg_right hg' (by positivity))
  have e2 : Z * (2 * (Z ^ 2) ^ 2 * (4 * (Z * h)) + Z ^ 2 * (Z * (Z ^ 2) ^ 12 * (2 * (Z ^ 2 * h)))) =
      8 * (Z ^ 6 * h) + 2 * (Z ^ 30 * h) := by ring
  rw [e2] at hFrame8
  have hLeZPowMul : h ≤ Z ^ 30 * h := le_mul_of_one_le_left h0 (one_le_pow₀ TraceOrthogonalAndProjectionBounds)
  have hZPowMulLe : Z ^ 6 * h ≤ Z ^ 30 * h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ TraceOrthogonalAndProjectionBounds (by norm_num)) h0
  have hDeltaLe4 : 2 ^ 2 * (Z ^ 30 * h) ≤ Z ^ 2 * (Z ^ 30 * h) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hZAux11 2) (h0.trans hLeZPowMul)
  have fourCoordinateTensor : (b : ℝ) ≤ b * h := le_mul_of_one_le_right (Nat.cast_nonneg b) h2
  linarith

end CanonicalHeights2.P.FieldPredicate
