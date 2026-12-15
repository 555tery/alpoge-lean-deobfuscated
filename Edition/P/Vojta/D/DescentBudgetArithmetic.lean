/- Reading edition
Collects arithmetic inequalities controlling budgets in the descent, including a
polynomial bound on the up function, power comparisons with cut weights, and combinations
of slope and height sums.
-/

module
public import P.Vojta.C.ContactFrameAtlasStatements
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

theorem up_dominates_budget_terms {r a k : ℕ} (hr : r ≤ a) (hk : k ≤ a) :
    4 ^ r + 2 * a + (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ up r a := by
  set b := a + 3 with hb
  have hThreeLeB : 3 ≤ b := by omega
  have hb1 : 0 < b := by omega
  have hrLeB : r ≤ b := by omega
  have hab : a ≤ b := by omega
  have hX : a * (2 * (2 * r * a * k) + 1) ≤ b ^ 5 := by
    have h1 : r * a * k ≤ a * a * a := Nat.mul_le_mul (Nat.mul_le_mul hr le_rfl) hk
    calc a * (2 * (2 * r * a * k) + 1) ≤ a * (4 * (a * a * a) + 1) := by
          apply Nat.mul_le_mul le_rfl; nlinarith
      _ ≤ b ^ 5 := by rw [hb]; ring_nf; nlinarith [Nat.zero_le (a ^ 5), Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]
  have hPowLe : r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b ^ (5 * r + 1) := by
    calc r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b * (b ^ 5) ^ r :=
          Nat.mul_le_mul hrLeB (Nat.pow_le_pow_left hX r)
      _ = b ^ (5 * r + 1) := by rw [← pow_mul, pow_succ]; ring
  have hpos : 1 ≤ b ^ (5 * r + 1) := Nat.one_le_pow _ _ hb1
  have hsum : a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b ^ (5 * r + 2) := by
    have : a ≤ b ^ (5 * r + 1) := le_trans hab (by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ (5 * r + 1) := Nat.pow_le_pow_right hb1 (by omega))
    calc a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ 2 * b ^ (5 * r + 1) := by omega
      _ ≤ b * b ^ (5 * r + 1) := Nat.mul_le_mul (by omega) le_rfl
      _ = b ^ (5 * r + 2) := by ring
  have hLeBSq : 2 * a + 5 ≤ b ^ 2 := by rw [hb]; nlinarith
  set M := b ^ (5 * r + 4) with hM
  have hLeM : (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ M := by
    calc (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ b ^ 2 * b ^ (5 * r + 2) :=
          Nat.mul_le_mul hLeBSq hsum
      _ = M := by rw [hM, ← pow_add]; ring_nf
  have h4 : 4 ^ r ≤ M := by
    calc 4 ^ r ≤ (b ^ 2) ^ r := Nat.pow_le_pow_left (by nlinarith) r
      _ = b ^ (2 * r) := by rw [← pow_mul, mul_comm]
      _ ≤ M := Nat.pow_le_pow_right hb1 (by omega)
  have hTwoALeM : 2 * a ≤ M := le_trans (by nlinarith : 2 * a ≤ b ^ 2) (Nat.pow_le_pow_right hb1 (by omega))
  calc 4 ^ r + 2 * a + (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ 3 * M := by omega
    _ ≤ b * M := Nat.mul_le_mul hThreeLeB le_rfl
    _ = b ^ (5 * r + 5) := by rw [hM]; ring
    _ ≤ up r a := by
      unfold up
      exact Nat.pow_le_pow_right hb1 (by nlinarith)

theorem doubled_pow_cut_weight_le {r a' A L : ℕ} (hr : 1 ≤ r) (h4 : 4 ^ r ≤ a') (hA : endpointCutWeight a' 10 ≤ A) :
    (2 * A) ^ (2 * (r - 1) + 2) * (endpointCutWeight a' 6 * L) ≤ A ^ (2 * r + 3) * L := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1 ≤ c := by omega
  have hA1 : 1 ≤ A := le_trans (Nat.one_le_pow _ _ (by omega)) hA
  have hLeACube : 4 ^ (s + 1) * endpointCutWeight a' 6 ≤ A ^ 3 := by
    calc 4 ^ (s + 1) * endpointCutWeight a' 6 ≤ c * c ^ 6 := Nat.mul_le_mul (by omega) le_rfl
      _ = c ^ 7 := by ring
      _ ≤ c ^ 10 := Nat.pow_le_pow_right hc1 (by norm_num)
      _ ≤ A := hA
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by norm_num)
  calc (2 * A) ^ (2 * (s + 1 - 1) + 2) * (endpointCutWeight a' 6 * L)
        = A ^ (2 * s + 2) * (4 ^ (s + 1) * endpointCutWeight a' 6) * L := by
          rw [show 2 * (s + 1 - 1) + 2 = 2 * (s + 1) by omega, mul_pow, pow_mul,
            show 2 ^ 2 = 4 by norm_num]; ring
    _ ≤ A ^ (2 * s + 2) * A ^ 3 * L := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hLeACube) le_rfl
    _ = A ^ (2 * (s + 1) + 3) * L := by ring

theorem nat_le_budget_of_specialization {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.StronglyAdmissible a X L L' J) {N : ℕ} (hN : N ≤ L') :
    (N : ℝ) ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have h0 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self (n := N)
  have hLtTwoPow : L' + 1 ≤ 2 ^ L' := Nat.lt_two_pow_self (n := L')
  have h1 : 2 ^ L' + 1 ≤ 2 ^ 2 ^ L' := Nat.lt_two_pow_self (n := 2 ^ L')
  have hP : 2 * (L' + 1) ≤ (m + 2) ^ size L' := by
    calc 2 * (L' + 1) ≤ 2 * 2 ^ L' := by omega
      _ = 2 ^ (L' + 1) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (by unfold size; omega)
      _ ≤ (m + 2) ^ size L' := Nat.pow_le_pow_left (by omega) _
  have hP' : (2 * ((L' : ℝ) + 1)) ≤ ((m + 2) ^ size L' : ℕ) := by exact_mod_cast hP
  have hLogTwo := Real.log_two_gt_d9
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hNLeL : (N : ℝ) ≤ L' := by exact_mod_cast hN
  have hPowNonneg : (0 : ℝ) ≤ ((m + 2) ^ size L' : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hLogTwoLeLogX hPowNonneg]

theorem slope_budget_combination {r c a k : ℕ} {J Λ G S C₁ C₂ : ℝ} (hr : 1 ≤ r) (hc : c + 2 ≤ 2 * r) (ha : 0 < a)
    (hk : 0 < k) (hS : ((2 * r * a * k : ℕ) : ℝ) * S ≤ 2 * (a * J)) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC : k * (C₁ + C₂) ≤ J) :
    G + min Λ (r * Λ) - 2 * J / k ≤ G + ((c / 2 + 1) * Λ - c / 2 * S - C₁) - C₂ := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hc' : (c : ℝ) + 2 ≤ 2 * r := by exact_mod_cast hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  push_cast at hS
  have hIndexJ : 0 ≤ J := le_trans (by positivity) hC
  have hrS : r * k * S ≤ J := by
    have : 2 * a * (r * k * S) ≤ 2 * a * J := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hLeDiv : c / 2 * S ≤ J / k := by
    rw [le_div_iff₀ hk']
    rcases le_or_gt S 0 with hS0 | hS0
    · nlinarith [mul_nonneg hc0 hk'.le, mul_nonpos_iff.2 (Or.inr ⟨hS0, mul_nonneg hc0 hk'.le⟩)]
    · have hd : (0 : ℝ) ≤ r - c / 2 := by linarith
      nlinarith [mul_nonneg hd (mul_pos hS0 hk').le]
  have hSumLeDiv : C₁ + C₂ ≤ J / k := by
    rw [le_div_iff₀ hk']; linarith
  have hMinLe : min Λ (r * Λ) ≤ (c / 2 + 1) * Λ := by
    rcases le_total 0 Λ with hL | hL
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have h2 : 2 * J / k = J / k + J / k := by ring
  linarith

theorem height_sum_budget_le {a a' n r R : ℕ} {J S₁ S₂ : ℝ} (hIndexJ : 0 ≤ J) (h₁ : S₁ ≤ a * J)
    (h₂ : S₂ ≤ n * ((2 * a + 4) * J + r * R)) (hrR : ((r * R : ℕ) : ℝ) ≤ J) (hn : a + (2 * a + 5) * n ≤ a') :
    S₁ + S₂ ≤ a' * J := by
  push_cast at hrR
  have hn' : (a : ℝ) + (2 * a + 5) * n ≤ a' := by exact_mod_cast hn
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (n : ℝ) * ((2 * a + 4) * J + r * R) ≤ n * ((2 * a + 5) * J) := by
    apply mul_le_mul_of_nonneg_left _ hnNonneg; linarith
  nlinarith [mul_le_mul_of_nonneg_right hn' hIndexJ]

end ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
