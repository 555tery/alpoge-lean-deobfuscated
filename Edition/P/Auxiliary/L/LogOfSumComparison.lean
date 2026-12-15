/- Reading edition
Shows that for natural numbers 0 < a < b, the logarithms of b and a + b differ by at most
log 2.
-/

module
public import P.Auxiliary.S.SignTableDiagonalApproxHardness

@[expose] public section

open UniqueFactorizationMonoid

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.RatioLimits

theorem abs_log_sub_log_add_le_log_two {a b : ℕ} (ha : 0 < a) (hab : a < b) : |Real.log b - Real.log (a + b : ℕ)| ≤ Real.log 2 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have ha' : (0 : ℝ) ≤ a := by positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hle : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb (by linarith)
  push_cast
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), sub_le_iff_le_add,
    ← Real.log_mul (by norm_num) hb.ne']
  exact Real.log_le_log (by linarith) (by linarith)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.RatioLimits
