/- Reading edition
Proves monotonicity and composition rules for iterated powers of two and bounds two
explicit expressions by towers of height nine.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain

@[expose] public section

namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open StatementData

theorem tower_succ (j x : ℕ) : expTower (j + 1) x = 2 ^ expTower j x := rfl

theorem tower_mono_input (j : ℕ) {x y : ℕ} (h : x ≤ y) : expTower j x ≤ expTower j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem le_tower (j x : ℕ) : x ≤ expTower j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [tower_succ]; exact ih.trans Nat.lt_two_pow_self.le

theorem tower_add (i j x : ℕ) : expTower (i + j) x = expTower i (expTower j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, tower_succ, tower_succ, ih]

theorem tower_mono {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : expTower i x ≤ expTower j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, tower_add]
  exact (tower_mono_input i hxy).trans (le_tower k _)

theorem two_mul_tower_le_tower_succ_input : ∀ j, 1 ≤ j → ∀ x, 2 * expTower j x ≤ expTower j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [tower_succ, tower_succ]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ expTower (j + 1) x ≤ 2 ^ expTower (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := two_mul_tower_le_tower_succ_input (j + 1) (by omega) x
    have h2 : 1 ≤ expTower (j + 1) x := by
      have := @Nat.one_le_two_pow (expTower j x)
      rwa [← tower_succ] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem tower_sq_le_tower_succ_input (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : expTower j x ^ 2 ≤ expTower j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [tower_succ, tower_succ, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := two_mul_tower_le_tower_succ_input i (by omega) x; omega)

theorem mul_le_tower_succ_input (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ expTower j x) (hz : z ≤ expTower j x) :
    y * z ≤ expTower j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (tower_sq_le_tower_succ_input j hj x))

private theorem nested_expression_le_tower_nine (d n u g : ℕ) (hu : u = expTower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 +
    d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (expTower 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      expTower 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = expTower 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have hNumerical : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (tower_mono_input 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [hNumerical]; omega))
  have hSixteenLe : expTower 3 1 = 16 := rfl
  have huSixteen : 16 ≤ u := by rw [hu, ← hSixteenLe]; exact tower_mono_input 3 (by omega)
  have hSqLeTowerSucc : ∀ y x, y ≤ expTower 3 x → y ^ 2 ≤ expTower 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (tower_sq_le_tower_succ_input 3 (by norm_num) x)
  have hu2 : u + 2 ≤ expTower 3 (a + 1) := by
    have := two_mul_tower_le_tower_succ_input 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ expTower 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ expTower 3 (a + 3) := hSqLeTowerSucc _ _ (hSqLeTowerSucc _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ expTower 3 (a + 3) := h4
  have hEighthPowLe : g + 1 ≤ expTower 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left huSixteen 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ expTower 3 (a + 3) := hSqLeTowerSucc _ _ (hSqLeTowerSucc _ _ (hSqLeTowerSucc _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ expTower 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left huSixteen 5
      have hTenPowEight : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have hSixteenPowFive : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [hTenPowEight, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (hSqLeTowerSucc _ _ (hSqLeTowerSucc _ _ hEighthPowLe))
  have hEBounds2 : E ≤ expTower 8 (a + 5) := by
    have := tower_add 5 3 (a + 5)
    rw [hE]; exact (tower_mono_input 5 hV).trans this.ge
  have hTwoLeE : E + 2 ≤ expTower 8 (a + 6) := by
    have h1 : 2 * expTower 8 (a + 5) ≤ expTower 8 (a + 6) := two_mul_tower_le_tower_succ_input 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ expTower 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (le_tower 8 _)
    omega
  have hgBound7 : g ≤ expTower 7 (a + 6) := by
    have := tower_mono (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have hTowerLe : (E + 2) ^ g ≤ expTower 8 (a + 7) :=
    calc (E + 2) ^ g ≤ expTower 8 (a + 6) ^ g := Nat.pow_le_pow_left hTwoLeE g
      _ = 2 ^ (expTower 7 (a + 6) * g) := by rw [show expTower 8 (a + 6) = 2 ^ expTower 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ expTower 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (mul_le_tower_succ_input 7 (by norm_num) le_rfl hgBound7)
      _ = expTower 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ expTower 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) hTowerLe
  have hAux2 : 10 * 2 ^ (E + 2) ^ g ≤ expTower 9 (a + 8) :=
    mul_le_tower_succ_input 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (le_tower 9 _)) hR
  have hPowBound8 : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ expTower 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ expTower 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left hAux2 _
      _ = 2 ^ (expTower 8 (a + 8) * (10 * (n + 1))) := by
          rw [show expTower 9 (a + 8) = 2 ^ expTower 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ expTower 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (mul_le_tower_succ_input 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (le_tower 8 _))))
      _ = expTower 9 (a + 9) := rfl
  have hAbsBound : 2 ^ (u + 2) ^ 3 ≤ expTower 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (tower_mono (show 4 ≤ 9 by norm_num) (by omega))
  exact mul_le_tower_succ_input 9 (by norm_num) hAbsBound hPowBound8

private theorem pow_two_mul_tower_nine_le (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * expTower 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      expTower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have hFunAux : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have hMulT2 : h + 1 ≤ expTower 8 c := hFunAux.trans (le_tower 8 c)
  rw [show expTower 9 c = 2 ^ expTower 8 c from rfl, show expTower 9 (c + 1) = 2 ^ expTower 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (tower_sq_le_tower_succ_input 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (expTower 8 c) hMulT2]

theorem tower_growth_estimates : PrimeDefects :=
  ⟨fun j _ _ h => tower_mono_input j h, le_tower, nested_expression_le_tower_nine, pow_two_mul_tower_nine_le⟩

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
