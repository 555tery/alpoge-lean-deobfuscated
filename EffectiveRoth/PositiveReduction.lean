import EffectiveRoth.CoordChange
import EffectiveRoth.ShearChoice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Reduction of binary form lower bounds to positive balanced inputs

Reading edition of Project 11 (`P.M11173`, lines 10–151), Alpöge–Anonymous–Claude.
Normalizes arbitrary coprime inputs `(x, y)` to nonnegative ordered coordinates `(u, v)`
with `v = max |x| |y|`, applies a shear `G'(A, B) = G(B - jA, A)` with `G'(1, 0) ≠ 0`,
and deduces `BinaryFormBound` at cutoff `shearCutoff C d = (C + 1) * (d + 2) ^ 2`
from `PositiveInputBound` at cutoff `C`.
-/

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M11173 · lines 29–32
private theorem exists_sign_mul_abs (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

-- Project 11 · P.M11173 · lines 34–60
theorem normalize_coprime_point {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsSquarefreeForm d F)
    {x y : ℤ} (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), IsSquarefreeForm d G ∧ formNorm G ≤ formNorm F ∧
      0 ≤ u ∧ u ≤ v ∧ v = max |x| |y| ∧ IsCoprime u v ∧ evalForm G u v = evalForm F x y := by
  obtain ⟨s, hs, hsx⟩ := exists_sign_mul_abs x
  obtain ⟨r, hr, hry⟩ := exists_sign_mul_abs y
  have hsr : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨coordChange s 0 0 r F, |x|, |y|, isSquarefreeForm_coordChange ?_ hF, ?_,
      abs_nonneg x, h, (max_eq_right h).symm,
      ⟨a * s, b * r, by linear_combination hab + a * hsx + b * hry⟩, ?_⟩
    · rcases hsr with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using formNorm_coordChange_le s 0 0 r hF.1
    · rw [evalForm_coordChange]
      simp only [zero_mul, add_zero, zero_add, hsx, hry]
  · refine ⟨coordChange 0 s r 0 F, |y|, |x|, isSquarefreeForm_coordChange ?_ hF, ?_,
      abs_nonneg y, h, (max_eq_left h).symm,
      ⟨b * r, a * s, by linear_combination hab + a * hsx + b * hry⟩, ?_⟩
    · rcases hsr with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using formNorm_coordChange_le 0 s r 0 hF.1
    · rw [evalForm_coordChange]
      simp only [zero_mul, add_zero, zero_add, hsx, hry]

-- Project 11 · P.M11173 · lines 62–83
theorem log_cutoff_transfer {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L')
    (hle : L' ≤ ((d : ℝ) + 2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) :
    (C : ℝ) * (1 + Real.log L') ≤ H := by
  have hlog : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlg hd0
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have hpos : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX hC0
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

-- Project 11 · P.M11173 · lines 85–149
theorem binary_form_of_positive_inputs (d C : ℕ) (κ : ℝ) (_hd : 3 ≤ d)
    (hpos : ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
      PositiveInputBound d κ C F)
    (F : MvPolynomial (Fin 2) ℤ) (hF : IsSquarefreeForm d F) :
    BinaryFormBound d κ 0 (shearCutoff C d) F := by
  unfold BinaryFormBound
  intro x y hxy hFxy hcutoff
  obtain ⟨G, u, v, hG, hnormG, hu, huv, hv, hcop, hevG⟩ := normalize_coprime_point hF hxy
  obtain ⟨j, hj1, hjd, hj⟩ := exists_shear_nonvanishing hG
  let G' := coordChange (-(j : ℤ)) 1 1 0 G
  have hG' : IsSquarefreeForm d G' := isSquarefreeForm_coordChange (Or.inr (by ring)) hG
  have hG'10 : evalForm G' 1 0 ≠ 0 := by
    rw [evalForm_coordChange]
    simpa using hj
  have hxv : |x| ≤ v := hv ▸ le_max_left _ _
  have hyv : |y| ≤ v := hv ▸ le_max_right _ _
  have hvpos : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hjd' : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjd
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have hcop' : IsCoprime v (u + j * v) := isCoprime_shear (j : ℤ) hcop
  have hevG' : evalForm G' v (u + j * v) = evalForm F x y := by
    rw [evalForm_coordChange, ← hevG]
    congr 1 <;> ring
  have hF1 : 1 ≤ formNorm F := one_le_formNorm (ne_zero_of_isSquarefreeForm hF)
  have hG'pos : 0 < formNorm G' :=
    lt_of_lt_of_le one_pos (one_le_formNorm (ne_zero_of_isSquarefreeForm hG'))
  have hG'norm : formNorm G' ≤ ((d : ℝ) + 2) ^ d * formNorm F :=
    (formNorm_shear_le hG.1 hjd).trans
      (mul_le_mul_of_nonneg_left hnormG (by positivity))
  have hmax : maxCoord x y = (v : ℝ) := by
    simp only [maxCoord, hv, Int.cast_max, Int.cast_abs]
  have hcast : ((shearCutoff C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold shearCutoff
    push_cast
    ring
  rw [hcast, hmax] at hcutoff
  have hvle : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hmin : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hvle
  have hC : (C : ℝ) * (1 + Real.log (formNorm G')) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hmin]
    exact log_cutoff_transfer hF1 hG'pos hG'norm hcutoff
  have hposG' := hpos G' hG' hG'10
  unfold PositiveInputBound at hposG'
  have key := hposG' v (u + j * v) hvpos (by linarith) hcop' (by nlinarith) hw'
    (by rw [hevG']; exact hFxy) hC
  simp only [hmin, hevG'] at key
  rw [sub_zero, hmax]
  exact key

end EffectiveRothReading
