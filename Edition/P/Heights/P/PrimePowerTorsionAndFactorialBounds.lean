/- Reading edition
Inverts prime-power multiplication on torsion of coprime order, proves related
nondivisibility statements, and bounds an explicit factorial expression by a tower
factorial.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.PrimePowerTorsionBounds
theorem wittAdditionPullback {C : Type} [AddCommGroup C] {p N : ℕ} (hp : p.Prime) (h : ¬ p ∣ N) (e : ℕ) {y : C} (o : N • y = 0) : ∃ t : ℤ, t • p ^ e • y = y := by
  obtain ⟨a, b, q⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
  refine ⟨a, ?_⟩
  have := congrArg (· • y) q
  simpa only [add_smul, mul_smul, natCast_zsmul, o, smul_zero, add_zero, one_smul] using this
theorem not_dvd_two_pow_mul_four_mul_pow {p M : ℕ} (hp : p.Prime) (h : ¬ p ∣ 4 * M) (a b : ℕ) : ¬ p ∣ 2 ^ a * (4 * M) ^ b := fun d =>
  ((Nat.Prime.dvd_mul hp).1 d).elim (fun d => h (((hp.dvd_of_dvd_pow d).trans (by norm_num)).mul_right M)) fun d => h (hp.dvd_of_dvd_pow d)
theorem hundred_le_lam (g x E : ℕ) (h : g + 65536 ≤ x) (hE : E = (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g)) :
    ((32 * (4 * E.factorial) ^ 2) ^ (2 * (8 * g))).factorial * ((8 ^ (2 * g)).factorial * (16 * (4 * E.factorial) ^ 2)) ≤ (x ^ x ^ x ^ x ^ x).factorial := by
  have x0 : 0 < x := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = x ^ 2 := ⟨_, rfl⟩
  have hQLower : (8 * g + 1) * 4 ^ 2 ≤ q := by nlinarith
  obtain ⟨x1, hEightLeX, hFourLeX, hThreeLeX, hSixteenGLeQ, hTwoGLeQ, q0⟩ : 32 * 4 ^ 2 ≤ x ∧ 8 ≤ x ∧ 4 ≤ x ∧ 3 ≤ x ∧ 2 * (8 * g) ≤ q ∧ 2 * g ≤ q ∧ 0 < q := by omega
  have hQAddLe : q + 5 ≤ q * x := by nlinarith
  obtain ⟨F, hF⟩ : ∃ F, F = x ^ q := ⟨_, rfl⟩
  have hFPos : 0 < F := hF ▸ Nat.pow_pos x0
  have e1 : E ≤ F := by
    refine hE.le.trans ((Nat.mul_le_mul (show 8 * g + 1 ≤ q by omega) (Nat.pow_le_pow_left hQLower _)).trans ?_)
    rw [← pow_succ', hF, hq, ← pow_mul]
    exact Nat.pow_le_pow_right x0 (by omega)
  have e2 : E.factorial ≤ x ^ (q * F) := (Nat.factorial_le e1).trans ((Nat.factorial_le_pow F).trans (by rw [pow_mul, ← hF]))
  have hFactBound : 32 * (4 * E.factorial) ^ 2 ≤ x ^ (q * F * 2 + 1) := by
    rw [pow_succ' x, pow_mul x _ 2, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul x1 (Nat.pow_le_pow_left e2 2)
  have a : (32 * (4 * E.factorial) ^ 2) ^ (2 * (8 * g)) ≤ x ^ ((q * F * 2 + 1) * q) := by
    rw [pow_mul x]
    exact (Nat.pow_le_pow_left hFactBound _).trans (Nat.pow_le_pow_right (Nat.pow_pos x0) hSixteenGLeQ)
  have b : 8 ^ (2 * g) ≤ x ^ ((q * F * 2 + 1) * q) :=
    (Nat.pow_le_pow_left hEightLeX _).trans (Nat.pow_le_pow_right x0 (hTwoGLeQ.trans (Nat.le_mul_of_pos_left q (Nat.succ_pos _))))
  have c : 16 * (4 * E.factorial) ^ 2 ≤ x ^ ((q * F * 2 + 1) * q) :=
    (Nat.mul_le_mul_right _ (by decide)).trans (hFactBound.trans (Nat.pow_le_pow_right x0 (Nat.le_mul_of_pos_right _ q0)))
  have d : q + 5 ≤ x ^ x ^ x := by
    refine le_trans ?_ (Nat.pow_le_pow_right x0 (hThreeLeX.trans (Nat.le_self_pow x0.ne' x)))
    rwa [pow_succ, ← hq]
  have e : (q * F * 2 + 1) * q + 1 ≤ x ^ x ^ x ^ x := by
    refine le_trans ?_ (Nat.pow_le_pow_right x0 d)
    have u : 0 < q * F := Nat.mul_pos q0 hFPos
    rw [pow_add, ← hF, show x ^ 5 = q * q * x by rw [hq]; ring, show F * (q * q * x) = q * F * q * x by ring]
    generalize q * F = v at u ⊢
    have w : q ≤ v * q := Nat.le_mul_of_pos_left q u
    refine le_trans ?_ (Nat.mul_le_mul_left _ hFourLeX)
    rw [add_mul, mul_right_comm]
    clear * - w q0
    omega
  have f : x ^ ((q * F * 2 + 1) * q) * 3 ≤ x ^ x ^ x ^ x ^ x :=
    (Nat.mul_le_mul_left _ hThreeLeX).trans ((pow_succ x _).symm.trans_le (Nat.pow_le_pow_right x0 e))
  have m : ∀ s t : ℕ, s.factorial * t.factorial ≤ (s + t).factorial := fun s t =>
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add s t)
  generalize x ^ x ^ x ^ x ^ x = y at f ⊢
  generalize (32 * (4 * E.factorial) ^ 2) ^ (2 * (8 * g)) = s at a ⊢
  generalize 8 ^ (2 * g) = t at b ⊢
  generalize 16 * (4 * E.factorial) ^ 2 = u at c ⊢
  generalize x ^ ((q * F * 2 + 1) * q) = T at a b c f
  refine le_trans ?_ (Nat.factorial_le (show s + (t + u) ≤ y by clear * - a b c f; omega))
  exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.self_le_factorial u)).trans (m t u))).trans (m _ _)
end CanonicalHeights2.P.PrimePowerTorsionBounds
