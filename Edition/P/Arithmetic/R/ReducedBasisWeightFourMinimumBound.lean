/- Reading edition
For a reduced basis family with bounded data and J large compared to the size, bounds the
weight-four successive minima by exp(J/m) for any positive m up to b.
-/

module
public import P.Arithmetic.L.LocalTraceScalingHeightEstimate
public import P.Arithmetic.Q.QuantitativeLocalTraceScaling

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Γ : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ}

theorem ReducedBasisFamily.PolynomialSizeBound.lam_four_le_exp (hΓ : IsWittGluingLogBound Γ) (hs : s.Admissible5)
    (hb : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Unit} (hV : V.PolynomialSizeBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (hIndexJ : (jump2^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (weightSpaceDimension s.σ.g 4)) :
    V.lam () ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : Good Γ := hΓ.1
  have hMulAux6 : b ≤ jump2^[7] Γ b := hG.le_iterated_jump_of_le 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (weightSpaceDimension s.σ.g 4) => V.lam () ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.exists_local_trace_scaling_data hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have hScale9 := h.height_lt_iterated_jump_mul_size2 hΓ hs (hb.mono hMulAux6) (hd.trans hMulAux6)
      (hV.mono hMulAux6) hm (hmb.trans hMulAux6)
    (hG.le_jump_iterate_of_le_count hA (by norm_num)) (by exact_mod_cast hG.le_jump_iterate_of_le_count hc (by norm_num))
  have hle : (jump2^[7] Γ)^[100] (jump2^[7] Γ b) ≤ jump2^[8] Γ b :=
    hG.le_next_jump_of_billion_iterates (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).one_le_size
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end ArithmeticCore.FrobeniusProjectiveFiltration
