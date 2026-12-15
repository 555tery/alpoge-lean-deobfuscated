/- Reading edition
Constructs a nonzero algebraic integer of bounded logarithmic house whose nonvanishing
under specialization prevents the rank of an integral matrix from decreasing.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements
import P.Arithmetic.R.RankPreservationOutsideExceptionalPrimes

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

theorem exists_rank_preservation_certificate : rankPreservationCertificate := by
  intro F _ _ m n A l hl hA
  classical
  set B := A.map (algebraMap (𝓞 F) F) with hB
  obtain ⟨a, c, ha, hDetAux4⟩ := ArithmeticCore.D.Matrix2.exists_full_rank_minor B
  set δ : 𝓞 F := (A.submatrix a c).det with hδ
  have hCastDeltaEq : ((δ : 𝓞 F) : F) = (B.submatrix a c).det := RingHom.map_det _ _
  have hDeltaNeZero : δ ≠ 0 := by
    intro h0
    apply hDetAux4
    rw [← hCastDeltaEq, h0]
    rfl
  refine ⟨δ, hDeltaNeZero, ?_, ?_⟩
  ·
    have hk : B.rank ≤ m := by
      simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := ((m + n + 1 : ℕ) : ℝ) * Real.exp l with hY
    have hOneLeY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
      (Real.one_le_exp hl)
    have hMinorEntryHouseLe : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l := by
      intro i j
      have h1 := Real.exp_le_exp.2 (hA (a i) (c j))
      rw [logHouse, Real.exp_log (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have hfac : ((B.rank.factorial : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank := by
      exact_mod_cast (Nat.factorial_le_pow B.rank).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house ((δ : 𝓞 F) : F) ≤ Y ^ (m + n) := by
      calc house ((δ : 𝓞 F) : F)
            ≤ (Fintype.card (Fin B.rank)).factorial * Real.exp l ^ Fintype.card (Fin B.rank) :=
            house_det_le_factorial_mul_pow4 _ _ (Real.exp_pos l).le hMinorEntryHouseLe
        _ = (B.rank.factorial : ℝ) * Real.exp l ^ B.rank := by rw [Fintype.card_fin]
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank * Real.exp l ^ B.rank :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Y ^ B.rank := by rw [hY, mul_pow]
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ hOneLeY (by omega)
    calc logHouse δ ≤ Real.log (Y ^ (m + n)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ hOneLeY) hh)
      _ = (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, hY, Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp]
          push_cast
          ring
  ·
    intro K _ φ hPhiNeZero
    have hMappedMinorDetNeZero : ((A.map φ).submatrix a c).det ≠ 0 := by
      have : (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) := rfl
      rw [this, ← RingHom.map_det]
      exact hPhiNeZero
    calc B.rank = Fintype.card (Fin B.rank) := (Fintype.card_fin _).symm
      _ ≤ (A.map φ).rank := ArithmeticCore.D.Matrix2.submatrix_det_bound _ a c hMappedMinorDetNeZero

end ArithmeticCore.NumberFields
