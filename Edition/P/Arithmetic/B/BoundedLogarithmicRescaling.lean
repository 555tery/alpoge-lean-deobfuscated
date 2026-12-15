/- Reading edition
Uses a logarithm ratio to choose an integer e with |e| ≤ R such that multiplying x by s⁻ᵉ
puts it in [s, 1].
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

theorem exists_bounded_rescaling_exponent : boundedIntegerRescaling := by
  intro s x R hs hs1 hx hR
  have hL : Real.log s < 0 := Real.log_neg hs hs1
  set y := Real.log x / Real.log s with hy
  have hyR : |y| ≤ R := by
    rw [hy, abs_div, div_le_iff₀ (abs_pos.mpr hL.ne)]
    exact hR
  have hfl := Int.floor_le y
  have hlt := Int.lt_floor_add_one y
  have hPowBound8 : 0 < s ^ (-⌊y⌋) := zpow_pos hs _
  have hlog : Real.log (x * s ^ (-⌊y⌋)) = Real.log x - ⌊y⌋ * Real.log s := by
    rw [Real.log_mul hx.ne' hPowBound8.ne', Real.log_zpow]
    push_cast
    ring
  have hxy : Real.log x = y * Real.log s := by
    rw [hy, div_mul_cancel₀ _ hL.ne]
  refine ⟨⌊y⌋, ?_, ?_, ?_⟩
  · rw [abs_le] at hyR ⊢
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact_mod_cast hfl.trans hyR.2
  · rw [← Real.log_le_log_iff hs (mul_pos hx hPowBound8), hlog, hxy]
    nlinarith
  · rw [← Real.log_nonpos_iff (mul_pos hx hPowBound8).le, hlog, hxy]
    nlinarith

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
