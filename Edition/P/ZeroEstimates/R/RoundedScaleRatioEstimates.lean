/- Reading edition
Bounds two integer choices formed from ceiling products and derives lower bounds for λ/k
and upper bounds for λ and λᶜ.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.LargeParameterEstimates

theorem nat_ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

theorem ceil_lam_ratio_product_bounds {c : ℕ} {T lo hi lam : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (hLoLeParam : lo ≤ lam)
    (hLamBound : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ hOneLeT5)
  have hx1 : (1 : ℝ) ≤ lam / lo := (one_le_div hlo).mpr hLoLeParam
  have hOneLeA3 : (1 : ℝ) ≤ ⌈lam / lo⌉₊ := hx1.trans (Nat.le_ceil _)
  have haAux6 := nat_ceil_le_two_mul hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have hHalfBound := nat_ceil_le_two_mul hP1
  have hLamPos : 0 < lam := hlo.trans_le hLoLeParam
  have hkle : (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := by
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ (2 * (lam / lo)) * (2 * (T ^ 24) ^ c) :=
          mul_le_mul haAux6 hHalfBound (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (lam / lo) * (T ^ 24) ^ c := by ring
  have hCeilProductPos : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := by
    have : (0 : ℝ) < ⌈(T ^ 24) ^ c⌉₊ := by linarith
    exact mul_pos (by linarith) this
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · calc (T ^ 24) ^ c = 1 * (T ^ 24) ^ c := (one_mul _).symm
      _ ≤ (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := mul_le_mul hOneLeA3 hm1 (by positivity) (by linarith)
  · have hScaledTPowLe : 32 * T ^ 5 ≤ 40 * T ^ 24 := by
      have : T ^ 5 ≤ T ^ 24 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
      have : 0 ≤ T ^ 5 := by positivity
      linarith
    have hHiDivLoNonneg : 0 ≤ hi / lo := by
      have : 0 ≤ hi := by
        by_contra hneg
        have hneg : hi < 0 := not_le.mp hneg
        have : 8 * T ^ 5 * hi < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
        linarith
      positivity
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := hkle
      _ ≤ 4 * (8 * T ^ 5 * hi / lo) * (T ^ 24) ^ c := by gcongr
      _ = (hi / lo) * (T ^ 24) ^ c * (32 * T ^ 5) := by ring
      _ ≤ (hi / lo) * (T ^ 24) ^ c * (40 * T ^ 24) := by gcongr
      _ = 40 * (hi / lo) * (T ^ 24) ^ (c + 1) := by ring
  · rw [div_le_div_iff₀ (by positivity) hCeilProductPos]
    calc lo * ((⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊) ≤ lo * (4 * (lam / lo) * (T ^ 24) ^ c) := by gcongr
      _ = lam * (4 * (T ^ 24) ^ c) := by field_simp

theorem eight_mul_ceil_ratio_succ_bounds {c : ℕ} {T lo hi : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ hOneLeT5 (by norm_num))
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div hlo).mpr hlh.le
  have hOneLeA3 : hi / lo ≤ (⌈hi / lo⌉₊ : ℝ) := Nat.le_ceil _
  have haAux6 := nat_ceil_le_two_mul hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have hHalfBound := nat_ceil_le_two_mul hP1
  set a : ℝ := (⌈hi / lo⌉₊ : ℝ) with ha
  set m : ℝ := (⌈(T ^ 24) ^ c⌉₊ : ℝ) with hm
  set P : ℝ := (T ^ 24) ^ c with hP
  set x : ℝ := hi / lo with hx
  have ham : x * 1 ≤ a * m := mul_le_mul hOneLeA3 (hP1.trans hm1) (by norm_num) (by linarith)
  have hAmBound : a * m ≤ (2 * x) * (2 * P) := mul_le_mul haAux6 hHalfBound (by linarith) (by linarith)
  have hTwoLeEightAMAddOne : (2 : ℝ) ≤ 8 * a * m + 1 := by nlinarith
  have hEightAMAddOnePos : (0 : ℝ) < 8 * a * m + 1 := by linarith
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 8 * hi / lo = 8 * x := by rw [hx]; ring
    rw [this]; nlinarith
  · nlinarith
  · have hxP : 1 ≤ x * P := one_le_mul_of_one_le_of_one_le hx1 hP1
    calc 8 * a * m + 1 ≤ 8 * ((2 * x) * (2 * P)) + x * P := by nlinarith
      _ = x * P * 33 := by ring
      _ ≤ x * P * (40 * T ^ 24) := by gcongr; linarith
      _ = 40 * x * (T ^ 24) ^ (c + 1) := by rw [hP]; ring
  · have : 1 / (8 * a * m + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTwoLeEightAMAddOne
    nlinarith
  · have heq : (8 * a * m + 1) * (2 * lo * (1 - 1 / (8 * a * m + 1))) = 16 * lo * (a * m) := by
      field_simp; ring
    rw [heq]
    have hLoMulXEqHi : lo * x = hi := by rw [hx]; field_simp
    calc 16 * lo * (a * m) ≤ 16 * lo * ((2 * x) * (2 * P)) := by gcongr
      _ = 64 * (lo * x) * P := by ring
      _ = 64 * hi * P := by rw [hLoMulXEqHi]
      _ ≤ 66 * hi * (P * T ^ 24) := by
          have hhi : 0 ≤ hi := by linarith
          have : P ≤ P * T ^ 24 := le_mul_of_one_le_right (by linarith) (by linarith)
          nlinarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by rw [hP]; ring

theorem scale_ratio_and_lam_power_bounds {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (hLamBound : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (hLamUpper : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ hOneLeT5 (by norm_num))
  set R : ℝ := T ^ 24 with hRDef
  have hS : (100 : ℝ) ≤ S := hR.trans hTS
  have hLoPos : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div hLoPos).mpr hlh.le
  have hSMulHiDivLoEq : S * hi / lo = S * (hi / lo) := by ring
  have hSLeSMulHiDivLo : S ≤ S * hi / lo := by rw [hSMulHiDivLoEq]; exact le_mul_of_one_le_right (by linarith) hx1
  set X : ℝ := S * hi / lo with hXDef5
  have hHundredLeX : (100 : ℝ) ≤ X := hS.trans hSLeSMulHiDivLo
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hRLeX : R ≤ X := hTS.trans hSLeSMulHiDivLo
  have hCombinedExponentLeC : (c + 3) * c + (c + 1) ≤ C := by nlinarith
  have hProdExponentLeC : (c + 2) * c ≤ C := by nlinarith
  have hLamLeHiMulRPow : lam ≤ hi * R ^ (c + 2) := by
    calc lam ≤ 66 * hi * R ^ (c + 1) := hLamUpper
      _ ≤ R * hi * R ^ (c + 1) := by gcongr; linarith
      _ = hi * R ^ (c + 2) := by ring
  refine ⟨?_, ?_, hLamLeHiMulRPow⟩
  · have hKMulRLeXPow : (k : ℝ) * R ≤ X ^ (c + 3) := by
      calc (k : ℝ) * R ≤ 40 * (hi / lo) * R ^ (c + 1) * R := by gcongr
        _ = 40 * ((hi / lo) * R) * R ^ (c + 1) := by ring
        _ ≤ X * X * X ^ (c + 1) := by
            have h1 : (hi / lo) * R ≤ X := by
              have := mul_le_mul_of_nonneg_left hTS (by positivity : (0 : ℝ) ≤ hi / lo)
              calc (hi / lo) * R ≤ (hi / lo) * S := this
                _ = X := by rw [hSMulHiDivLoEq]; ring
            have h2 : R ^ (c + 1) ≤ X ^ (c + 1) := pow_le_pow_left₀ (by linarith) hRLeX _
            gcongr; linarith
        _ = X ^ (c + 3) := by ring
    have hFourMulRPowLeXPow : 4 * R ^ c ≤ X ^ (c + 1) := by
      calc 4 * R ^ c ≤ X * X ^ c :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hRLeX c) (by positivity) (by linarith)
        _ = X ^ (c + 1) := by ring
    have hXPowMulFourRPowLeLo : X ^ ((c + 3) * c) * (4 * R ^ c) ≤ lo := by
      calc X ^ ((c + 3) * c) * (4 * R ^ c) ≤ X ^ ((c + 3) * c) * X ^ (c + 1) := by gcongr
        _ = X ^ ((c + 3) * c + (c + 1)) := (pow_add X _ _).symm
        _ ≤ X ^ C := pow_le_pow_right₀ hX1 hCombinedExponentLeC
        _ ≤ lo := hX
    calc ((k : ℝ) * R) ^ c ≤ (X ^ (c + 3)) ^ c := pow_le_pow_left₀ (by positivity) hKMulRLeXPow c
      _ = X ^ ((c + 3) * c) := by rw [← pow_mul]
      _ ≤ lo / (4 * R ^ c) := by rw [le_div_iff₀ (by positivity)]; exact hXPowMulFourRPowLeLo
      _ ≤ lam / k := ht
  · have hOneLeHiMulS : (1 : ℝ) ≤ hi * S := by nlinarith
    have hl : lam ≤ (hi * S) ^ (c + 2)     := by
      calc lam ≤ hi * R ^ (c + 2) := hLamLeHiMulRPow
        _ ≤ hi * S ^ (c + 2) := by gcongr
        _ ≤ hi ^ (c + 2) * S ^ (c + 2)     := by
            gcongr; exact le_self_pow₀     hhi (by omega)
        _ = (hi * S) ^ (c + 2) := by ring
    calc lam ^ c ≤ ((hi * S) ^ (c + 2))    ^ c := pow_le_pow_left₀ hLamBound.le hl c
      _ = (hi * S) ^ ((c + 2) * c) := by   rw [← pow_mul]
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ hOneLeHiMulS hProdExponentLeC
      _ ≤ Y := hY

end ZeroEstimates.LargeParameterEstimates
