import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import EffectiveRoth.Approximation

/-!
# Exponent accounting and the binary-form-to-Roth reduction

Reading edition of project 11, `P.M16800` (lines 10–327).
Handles the degree-2 case via Liouville's inequality, reduces arbitrary fractions `x / y` to
coprime fractions `x' / y'`, proves the Chernoff-type admissibility bound
`SimpleAdmissible (paramN d t) d (2 + 5 / (6 * (t + 1)))`, and assembles
`roth_family_of_binary_form_family : BinaryToRothReduction`.
-/

namespace EffectiveRothReading

-- Project 11 · P.M16800 · lines 10–29
theorem log_factor_le {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLPos : 0 < L := by linarith
  have hL1Pos : 0 < L + 1 := by linarith
  have hLogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLogD : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdPos
  have hLog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hLogL1 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log hL1Pos h2
    rw [Real.log_mul two_ne_zero hLPos.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos hdPos hLPos).ne' (pow_ne_zero _ hL1Pos.ne'),
    Real.log_mul hdPos.ne' hLPos.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hLogL1 hdPos.le, mul_le_mul_of_nonneg_right hdOne hLogL]

-- Project 11 · P.M16800 · lines 30–46
theorem exists_coprime_fraction (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, hgcop, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
    hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hy'Pos : 0 < y' := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨x', y', hy'Pos, ?_, Int.isCoprime_iff_gcd_eq_one.mpr hgcop, ?_⟩
  · nlinarith
  · have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by exact_mod_cast hy'Pos.ne'
    rw [hx, hy']
    push_cast
    field_simp

-- Project 11 · P.M16800 · lines 47–56
theorem rpow_le_of_log_mul_le {y e B : ℝ} (hy : 0 < y) (hB : 0 < B)
    (h : Real.log y * e ≤ Real.log B) : y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem rpow_lt_of_log_mul_lt {y e B : ℝ} (hy : 0 < y) (hB : 0 < B)
    (h : Real.log y * e < Real.log B) : y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

-- Project 11 · P.M16800 · lines 57–159
/-- Upgrades a close coprime rational approximation bound in degree `≥ 3` (combined with
Liouville's bound for small denominators and degree `2`) to a full `RothBoundAt` estimate. -/
theorem rothBoundAt_of_coprime_close {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hClose : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d →
      Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (polyNorm f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) /
          ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d) < |α - x / y|) :
    RothBoundAt d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy hyLog
  have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hL : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible hfd hd hirr
  have hLogL : 0 ≤ Real.log (polyNorm f) := Real.log_nonneg hL
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set F := 1 + Real.log (polyNorm f) with hFdef
  have hF1 : 1 ≤ F := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have hT1 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have heT : e * T = 1 := by
    rw [he]
    field_simp
  have hCF : 0 ≤ C * F := mul_nonneg hC (by linarith)
  have hScale : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * F ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) hCF]
  have hScaleE : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * F ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left hScale he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * F
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * F) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * F) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * F * (e * T) by ring, heT, mul_one]
      _ ≤ e * Real.log y := this
  have hLogY : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push Not at h1
  have hDenPos : 0 < (d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d := by
    have : (0 : ℝ) < polyNorm f + 1 := by linarith
    have : (0 : ℝ) < polyNorm f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have hLogDen : Real.log ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d) ≤ 2 * d * F :=
    log_factor_le (by omega) hL
  obtain ⟨x', y', hy'Pos, hy'Le, hcop, heq⟩ := exists_coprime_fraction x hy
  have hy'PosR : (0 : ℝ) < y' := by exact_mod_cast hy'Pos
  have hy'1 : (1 : ℝ) ≤ y' := by exact_mod_cast hy'Pos
  have hLogY'Le : Real.log y' ≤ Real.log y := Real.log_le_log hy'PosR (by exact_mod_cast hy'Le)
  have hLogY' : 0 ≤ Real.log y' := Real.log_nonneg hy'1
  rw [heq] at h1 ⊢
  by_cases hBig : 3 ≤ d ∧ C * F ≤ Real.log y'
  · have hR := hClose hBig.1 f hfd hirr α hα x' y' hy'Pos hcop h1 hBig.2
    refine lt_of_le_of_lt ?_ hR
    have hBPos : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) /
        ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d) := by positivity
    apply rpow_le_of_log_mul_le hyPos hBPos
    rw [Real.log_div (Real.rpow_pos_of_pos hy'PosR _).ne' hDenPos.ne', Real.log_rpow hy'PosR]
    have h11 : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h11]
    have hK' : Real.log ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8)
        (by linarith : (0 : ℝ) ≤ F)]
    linarith [mul_le_mul_of_nonneg_left hLogY'Le (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hLio := liouville_approximation_bound hfd hd hirr hα hy'Pos h1
    refine lt_of_lt_of_le ?_ hLio
    have hBPos : 0 < 1 / ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d * (y' : ℝ) ^ d) := by
      positivity
    apply rpow_lt_of_log_mul_lt hyPos hBPos
    rw [one_div, Real.log_inv, Real.log_mul hDenPos.ne' (pow_pos hy'PosR d).ne', Real.log_pow]
    by_cases hd3 : 3 ≤ d
    · have hlt : Real.log y' < C * F := by
        by_contra hc
        exact hBig ⟨hd3, not_lt.mp hc⟩
      have hdPosR : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * F) := mul_lt_mul_of_pos_left hlt hdPosR
      have hB : (d : ℝ) * (C * F) + 2 * d * F ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have hTle : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤
              16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) hCF,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ F)]
      have heLogY : 0 ≤ e * Real.log y := mul_nonneg he0.le hLogY
      linarith
    · have hd2 : d = 2 := by omega
      subst hd2
      have hA : (((2 : ℕ) : ℝ)) * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at hScaleE hLogDen hA ⊢
      linarith

-- Project 11 · P.M16800 · lines 160–244
/-- Converts a `BinaryFormFamilyBound` hypothesis into the close coprime approximation bound. -/
theorem coprime_close_of_binaryFormFamily {C : ℕ → ℕ → ℕ → ℕ} (hC : BinaryFormFamilyBound C)
    {d t : ℕ} (hK : SimpleAdmissible (paramN d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α - x / y| ≤ 1)
    (hY : (C (paramN d t) d (paramT t) : ℝ) * (1 + Real.log (polyNorm f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) /
      ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d) < |α - x / y| := by
  have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hT1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hParamT : 1 / (((paramT t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((paramT t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold paramT; push_cast; ring]
  have hT12 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hT6 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hSlack : 1 / (((paramT t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [hParamT]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((paramT t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [hParamT]
    field_simp
    ring
  have hn : 2 ≤ paramN d t := by
    unfold paramN
    omega
  have hF0 : evalForm (homogenize d f) x y ≠ 0 :=
    eval_homogenize_ne_zero hfd (by omega) hirr x y hy.ne'
  have hM : (y : ℝ) ≤ maxCoord x y := by
    unfold maxCoord
    rw [abs_of_pos hyPos]
    exact le_max_right _ _
  have hMp : 0 < maxCoord x y := lt_of_lt_of_le hyPos hM
  have hLogM : (C (paramN d t) d (paramT t) : ℝ) * (1 + Real.log (formNorm (homogenize d f))) ≤
      Real.log (maxCoord x y) := by
    rw [formNorm_homogenize]
    exact hY.trans (Real.log_le_log hyPos hM)
  have hForm := hC (paramN d t) d (paramT t) hn hd _ hK hSlack (homogenize d f)
    (isSquarefreeForm_homogenize hfd hirr) x y hxy hF0 hLogM
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((paramT t : ℕ) : ℝ) + 1) with hEdef
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    linarith
  have hAbsPos : (0 : ℝ) < |((evalForm (homogenize d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have hPowM : maxCoord x y ^ E < |((evalForm (homogenize d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log hAbsPos]
    apply Real.exp_lt_exp.mpr
    linarith [hForm]
  have hPowY : (y : ℝ) ^ E < |((evalForm (homogenize d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow hyPos.le hM hE0) hPowM
  have hUpper := abs_eval_homogenize_le hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hyPos, ← hsum, hEdef]
    congr 1
    ring
  have hL : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible hfd (by omega) hirr
  have hdPos : (0 : ℝ) < d := by linarith
  have hDenPos : 0 < (d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d := by
    have : (0 : ℝ) < polyNorm f + 1 := by linarith
    have : (0 : ℝ) < polyNorm f := by linarith
    positivity
  rw [div_lt_iff₀ hDenPos]
  have hMul : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * polyNorm f * (polyNorm f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le hPowY hUpper
  have := lt_of_mul_lt_mul_left hMul (pow_nonneg hyPos.le d)
  linarith

-- Project 11 · P.M16800 · lines 246–316
/-- Chernoff-type exponent admissibility at `n = paramN d t` and `κ = 2 + 5 / (6 * (t + 1))`. -/
theorem simpleAdmissible_paramN {d : ℕ} (_hd : 1 ≤ d) (t : ℕ) :
    SimpleAdmissible (paramN d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold SimpleAdmissible
  have hT1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hTne : (t : ℝ) + 1 ≠ 0 := by linarith
  have hδPos : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have hδLe : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hδPos hδLe ⊢
  have h2δ : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have h1x : 0 ≤ 1 - x := by
    have h1xEq : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1xEq]
    exact div_nonneg (by linarith) (by positivity)
  have h12tx : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have hEq : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [hEq, le_div_iff₀ (by positivity)]
    nlinarith
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hcast : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hpow12 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ h1x hexp _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hcast]; linarith)
      _ ≤ 1 / 2 := hexp1
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : paramN d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold paramN
    ring
  have hpn : (1 - x) ^ paramN d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ paramN d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one h1x (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg h1x _) hpow12 _
  have hdBound : (d : ℝ) * (1 - x) ^ paramN d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ paramN d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ paramN d t * (1 - x) ^ paramN d t)
      = ((2 + δ) ^ 2) ^ paramN d t * ((d : ℝ) * (1 - x) ^ paramN d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ paramN d t * 1 := mul_le_mul_of_nonneg_left hdBound (by positivity)
    _ = ((2 + δ) ^ 2) ^ paramN d t := mul_one _

-- Project 11 · P.M16800 · lines 318–326
/-- Full reduction from a family of binary-form bounds (`BinaryFormFamilyBound C`)
to an explicit Roth-type approximation family (`RothBoundFamily (rothCutoff C)`). -/
theorem roth_family_of_binary_form_family : BinaryToRothReduction := by
  intro C hC d t hd
  have h := rothBoundAt_of_coprime_close (t := t) hd (C := (C (paramN d t) d (paramT t) : ℝ))
    (Nat.cast_nonneg _)
    (fun hd3 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      coprime_close_of_binaryFormFamily hC (simpleAdmissible_paramN (by omega) t)
        hd3 hfd hirr hα hy hxy h1 hY)
  unfold rothCutoff
  push_cast
  exact h

end EffectiveRothReading
