import EffectiveRoth.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness Parameters for Effective Roth's Theorem

Reading edition of project 11, `P.M10391` (lines 8–18, 64–66), `P.M74725` (lines 8–15),
`P.M75506` (lines 122–138), and `P.M33124`.

Defines the explicit parameter schedule (`paramE`, `elimBound`, `paramK`, `paramH`,
`witnessLevel`, `scaledCutoff`, `witnessCutoff`), the witness constraint predicates
(`GoodWitnessParams`, `WitnessConstraints`), and proves `admissible_binary_parameters`
showing that every `SimpleAdmissible n d κ` admits valid witness parameters satisfying the
strict binary-growth inequality.
-/

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M10391 · lines 8, 12, 18
/-- Auxiliary exponent parameter `e` in the binary-form construction. -/
def paramE (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

-- Project 11 · P.M74725 · line 8
/-- Elimination degree bound at depth `S` and level `N`. -/
def elimBound (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

-- Project 11 · P.M10391 · line 12
/-- Exponent parameter `K` in the binary-form construction. -/
def paramK (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (paramE n d t + 1)

-- Project 11 · P.M74725 · line 10
/-- Height/degree parameter `h` in the binary-form construction. -/
def paramH (n d t : ℕ) : ℕ := elimBound (2 * (n - 1)) (paramE n d t) + paramK n d t + 4 * n

-- Project 11 · P.M74725 · line 12
/-- Witness level `k` used for the zero-estimate and elimination bounds. -/
def witnessLevel (n d t : ℕ) : ℕ := 6 * paramH n d t + paramE n d t + 8 * (d + 2)

-- Project 11 · P.M74725 · lines 14–15
/-- Witness cutoff obtained by composing `shearCutoff` and `scaledCutoff` at `witnessLevel`. -/
def witnessCutoff (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  shearCutoff (scaledCutoff (B (witnessLevel n d t)) (B (witnessLevel n d t)) (witnessLevel n d t)) d

-- Project 11 · P.M10391 · lines 64–66
/-- Numeric parameter conditions required for the witness construction. -/
def GoodWitnessParams (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

-- Project 11 · P.M75506 · lines 122–125
/-- Structural constraints linking the witness parameters `(n, d, k, K, h, e, t₀, ν)`. -/
def WitnessConstraints (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    elimBound (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

-- Project 11 · P.M33124 · lines 9–37
private theorem admissible_kappa_sq_bound {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (hκ : 2 ≤ κ)
    (hκn : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with ha_def
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [ha_def]
    field_simp
    ring
  have ha1 : a ≤ 1 := by
    rw [ha_def, div_le_one hκ2]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have hpow : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [hpow, mul_div_assoc', div_le_one (by positivity)]
    exact hκn
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have hnaκ : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [ha_def]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna hκ2.le]

-- Project 11 · P.M33124 · lines 39–93
private theorem binary_parameter_strict_ineq {n : ℕ} {d κ e ν η : ℝ}
    (hn : 1 ≤ n) (hd : 3 ≤ d) (hκ : 2 ≤ κ) (hκd : κ < d)
    (hκn : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (hκν : κ * ν ≤ (1 - η) * e) (hηe : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have hκ0 : 0 < κ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := admissible_kappa_sq_bound hd hκ hκn
  set lam : ℝ := κ - 2 with hlam_def
  have hlam0 : 0 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by
    rcases hlam0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have hκ3 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have hlin : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left hκν hlam0
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← hηe]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 hκ0.le
    have h4 : 2 + lam = κ := by rw [hlam_def]; ring
    rw [h4]
    nlinarith
  have hnonneg : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have hsq_lt : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ hlin hnonneg two_ne_zero
  have hpow_lt : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ hsq_lt (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n =
      (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by
      rw [hlam_def]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at hpow_lt
  have hd0 : 0 < d := by linarith
  have hκ2n : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have hmul : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) :=
          mul_lt_mul_of_pos_left hpow_lt hd0
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right hκn hB
  exact lt_of_mul_lt_mul_left hmul hκ2n.le

-- Project 11 · P.M33124 · lines 95–214 & P.M75506 · lines 134–138
/-- Every `SimpleAdmissible n d κ` (with `2 ≤ n`, `3 ≤ d`, `1 / (t + 1) ≤ d - κ`) admits
witness parameters `(K, h, e, t₀, ν, lam)` satisfying `GoodWitnessParams`,
`WitnessConstraints`, and the strict binary-growth inequality. -/
theorem admissible_binary_parameters :
    ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
      ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
        GoodWitnessParams n d (witnessLevel n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        WitnessConstraints n d (witnessLevel n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
        (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) <
          (1 + lam) ^ n * (e : ℝ) ^ (2 * n) := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨hκ2, hκn⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hβ_def
  set e : ℕ := paramE n d t
  set K : ℕ := paramK n d t
  set h : ℕ := paramH n d t
  set k : ℕ := witnessLevel n d t
  have he_eq : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hK_eq : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hh_eq : h = elimBound (2 * (n - 1)) e + K + 4 * n := rfl
  have hk_eq : k = 6 * h + e + 8 * (d + 2) := rfl
  have he_lb : 64 * d ^ 2 ≤ e := by
    rw [he_eq]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr; all_goals omega
  have hd2_lb : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have he4 : 4 ≤ e := by omega
  have h2d3_K : (2 * d) ^ 3 ≤ K := by
    have hd_ineq : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hd_ineq
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le he_lb)
      _ = K := hK_eq.symm
  have hnd : 6 ≤ n * d := le_trans (by norm_num) (Nat.mul_le_mul hn hd)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hβ0 : 0 < β := by rw [hβ_def]; positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hndR : (6 : ℝ) ≤ n * d := by exact_mod_cast hnd
  have hκ0 : 0 < κ := by linarith
  have hκβd : κ + β ≤ d := by linarith
  have hκd_le : κ ≤ d := by linarith
  have hκd : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [he_eq]; push_cast; ring
  have he_pos : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast he4
    linarith
  have hβe : β * e = 32 * n * d ^ 2 := by
    rw [heR, hβ_def, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1.ne', mul_one]
  set η : ℝ := β / (4 * κ) with hη_def
  have h4κη : 4 * κ * η = β := by
    rw [hη_def, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hκ0).ne'
  have hη0 : 0 < η := div_pos hβ0 (by linarith)
  have h8η : 8 * η ≤ 1 := by
    have hβ1 : β ≤ 1 := by
      have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
      rw [div_one] at this
      exact this
    linarith [mul_le_mul_of_nonneg_right hκ2 hη0.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg hβ0.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with hx_def
  have hκx : κ * x = (1 - η) * (e : ℝ) := by
    rw [hx_def, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hκ0.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) he_pos.le) hκ0.le
  have hx_lb_mul : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right hκd_le (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [hβe]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq he_pos.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hκx
  have hx_lb : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hx_lb_mul hκ0
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans hx_lb (mul_le_mul_of_nonneg_right hκβd hx0)
  have hx16n : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊
  have hν_le : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have hν_lb : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν + 1 - 4 * n
  have ht₀_add : t₀ + 4 * n = ν + 1 := by omega
  have ht₀_addR : (t₀ : ℝ) + 4 * n = ν + 1 := by exact_mod_cast ht₀_add
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left hν_le hκ0.le
  have h2ν_le_eR : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right hκ2 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν),
        mul_nonneg hη0.le he_pos.le]
  have h2ν_le_e : 2 * ν ≤ e := by exact_mod_cast h2ν_le_eR
  have ht₀_le_e : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d ht₀_le_e
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hK_eq.symm
  have hdtR : (d : ℝ) * t₀ ≤ K := by exact_mod_cast hdt
  have ht₀_nonneg : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg t₀
  have hk_lbR : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_ratio : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  have hκηe : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * h4κη + (1 / 4 : ℝ) * hβe
  have hstrict := binary_parameter_strict_ineq (n := n) (d := (d : ℝ)) (by omega) hd3 hκ2 hκd hκn
    he_pos (Nat.cast_nonneg ν) (by linarith) hκηe
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, hstrict⟩
  · unfold GoodWitnessParams
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hκβd ht₀_nonneg]
    · have htmp : (κ + β) * (x - 5 * n) ≤ (κ + β) * ((t₀ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hκβd (by positivity : (0 : ℝ) ≤ 5 * n)]
  · unfold WitnessConstraints
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end EffectiveRothReading
