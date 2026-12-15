/- Reading edition
Constructs integer solutions to paired quadratic norm equations with prescribed parity and
3-adic divisibility, and deduces that 125a⁶ + b⁶ + 2c⁶ = 2d⁶ has infinitely many primitive
nonzero solutions.
-/

import Mathlib

namespace ArithmeticCore.DiophantineExamples

theorem exists_quadratic_pair_solution_divisible (n : ℕ) : ∃ x y z w : ℤ, x ^ 2 + x * y - y ^ 2 = 5 * z ^ 2 ∧
    x ^ 2 - x * y - y ^ 2 = w ^ 2 ∧
    Even x ∧ Odd y ∧ ¬ 3 ∣ y ∧ 3 ^ (n + 1) ∣ x + y := by
  induction n with
  | zero => exact ⟨2, 1, 1, 1, by decide⟩
  | succ n h =>
    obtain ⟨x, y, z, w, h1, h2, ex, hySpec, hCubeAux, h3⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, x = 3 * k - y := have ⟨k, hk⟩ := (dvd_pow_self 3 n.succ_ne_zero).trans h3; ⟨k, by omega⟩
    generalize hx : 3 * k - y = x at *
    refine ⟨-x * (x ^ 8 - 6 * x ^ 4 * y ^ 4 + 12 * x ^ 2 * y ^ 6 - 3 * y ^ 8),
      y * (3 * (x ^ 8 - 4 * x ^ 6 * y ^ 2 + 2 * x ^ 4 * y ^ 4) - y ^ 8),
      z * (x ^ 8 - 4 * x ^ 6 * y ^ 2 + 10 * x ^ 4 * y ^ 4 - 4 * x ^ 2 * y ^ 6 + y ^ 8 -
        2 * x * y * (x ^ 6 + x ^ 4 * y ^ 2 - x ^ 2 * y ^ 4 - y ^ 6)),
      w * (x ^ 8 - 4 * x ^ 6 * y ^ 2 + 10 * x ^ 4 * y ^ 4 - 4 * x ^ 2 * y ^ 6 + y ^ 8 +
        2 * x * y * (x ^ 6 + x ^ 4 * y ^ 2 - x ^ 2 * y ^ 4 - y ^ 6)),
      by rw [mul_pow z, ← mul_assoc 5, ← h1]; ring, by rw [mul_pow w, ← h2]; ring, ex.neg.mul_right _,
      hySpec.mul (Even.sub_odd ?_ hySpec.pow), fun c => hCubeAux ((Int.prime_three.dvd_or_dvd c).elim id fun c => ?_), ?_⟩
    · convert ex.mul_right (3 * (x ^ 7 - 4 * x ^ 5 * y ^ 2 + 2 * x ^ 3 * y ^ 4)) using 1; ring
    · exact Int.prime_three.dvd_of_dvd_pow ((dvd_sub_right (dvd_mul_right 3 _)).1 c)
    · have : (3 : ℤ) ∣ -((x + y) * (x ^ 7 - 5 * x ^ 6 * y + 9 * x ^ 5 * y ^ 2 - x ^ 4 * y ^ 3 - 13 * x ^ 3 * y ^ 4 +
          21 * x ^ 2 * y ^ 5 - 17 * x * y ^ 6 + 13 * y ^ 7) - 3 * (4 * y ^ 8)) :=
        ((Dvd.dvd.mul_right ⟨k, by omega⟩ _).sub (dvd_mul_right _ _)).neg_right
      rw [pow_succ]
      exact (mul_dvd_mul h3 this).trans (dvd_of_eq (by ring))

theorem sextic_equation_infinite_primitive_solutions : {v : Fin 4 → ℤ | 125 * v 0 ^ 6 + v 1 ^ 6 + 2 * v 2 ^ 6 =
    2 * v 3 ^ 6 ∧ (∀ i, v i ≠ 0) ∧
    Finset.univ.gcd v = 1}.Infinite := by
  refine Set.Infinite.of_image (fun v => (v 3 + v 2).natAbs) (Set.infinite_of_forall_exists_gt fun n => ?_)
  obtain ⟨x, y, z, w, h1, h2, ex, hySpec, hCubeAux, h3⟩ := exists_quadratic_pair_solution_divisible n
  obtain ⟨v, hWitness, g⟩ := Finset.extract_gcd ![z, w, y, x] Finset.univ_nonempty
  generalize Finset.univ.gcd ![z, w, y, x] = d at hWitness
  obtain rfl : z = d * v 0 := hWitness 0 (Finset.mem_univ _)
  obtain rfl : w = d * v 1 := hWitness 1 (Finset.mem_univ _)
  obtain rfl : y = d * v 2 := hWitness 2 (Finset.mem_univ _)
  obtain rfl : x = d * v 3 := hWitness 3 (Finset.mem_univ _)
  have d0 : d ≠ 0 := by rintro rfl; simp at hCubeAux
  have one_le_I_one := ((ex.pow_of_ne_zero two_ne_zero).add (ex.mul_right (d * v 2))).sub_odd (hySpec.pow (n := 2))
  have three_le_two_pow_I_one := ((ex.pow_of_ne_zero two_ne_zero).sub (ex.mul_right (d * v 2))).sub_odd (hySpec.pow (n := 2))
  have one_le_Co := ex.add_odd hySpec
  rw [← mul_add] at h3 one_le_Co
  have h4 := Int.prime_three.pow_dvd_of_dvd_mul_left _ (fun c => hCubeAux (c.mul_right _)) h3
  refine ⟨_, ⟨v, ⟨mul_left_cancel₀ (pow_ne_zero 6 d0) ?_, fun i c => ?_, g⟩, rfl⟩, ?_⟩
  · rw [show d ^ 6 * (125 * v 0 ^ 6 + v 1 ^ 6 + 2 * v 2 ^ 6) =
      (5 * (d * v 0) ^ 2) ^ 3 + ((d * v 1) ^ 2) ^ 3 + 2 * (d * v 2) ^ 6 by ring, ← h1, ← h2]; ring
  · fin_cases i
    · rw [h1, show v 0 = 0 from c] at one_le_I_one; simp at one_le_I_one
    · rw [h2, show v 1 = 0 from c] at three_le_two_pow_I_one; simp at three_le_two_pow_I_one
    · rw [show v 2 = 0 from c] at hCubeAux; simp at hCubeAux
    · rw [show v 3 = 0 from c, zero_add] at h3; exact hCubeAux ((dvd_pow_self 3 n.succ_ne_zero).trans h3)
  · have := Nat.le_of_dvd (Int.natAbs_pos.2 fun c => by rw [c] at one_le_Co; simp at one_le_Co) (Int.natAbs_dvd_natAbs.2 h4)
    rw [Int.natAbs_pow] at this
    exact (n.lt_succ_self.trans (Nat.lt_pow_self (by norm_num))).trans_le this

end ArithmeticCore.DiophantineExamples
