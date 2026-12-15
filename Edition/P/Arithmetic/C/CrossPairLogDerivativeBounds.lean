/- Reading edition
Combines logarithmic derivative identities and seventh-power estimates to show that a
strict gap between pair bounds forces cancellation and, for equal coordinate valuations, a
strict derivative inequality.
-/

import P.Arithmetic.C.CrossPairCoordinateBoundStatements

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes
open Classical ArithmeticCore.PadicCubicGrowth Equiv

namespace cancellation_of_pair_bound_gap

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem block_vector_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = logDeriv2 D a - logDeriv2 D b := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem sum_mul_block_vector_eq_zero {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) :
    u 0 * logDeriv2 D (u 0) + u 1 * logDeriv2 D (u 1) + u 2 * logDeriv2 D (u 2) + u 3 * logDeriv2 D (u 3) = 0 := by
  have e : ∀ i, u i * logDeriv2 D (u i) = D (u i) := fun i => by
    unfold logDeriv2
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem pp_self (w : Valuation F Γ) {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [block_vector_div D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem pp_symm (w : Valuation F Γ) {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [block_vector_div D (hu.ne i) (hu.ne j), block_vector_div D (hu.ne j) (hu.ne i)]
  have : logDeriv2 D (u j) - logDeriv2 D (u i) = -(logDeriv2 D (u i) - logDeriv2 D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem full_bound_le_of_cross_pair_bounds (w : Valuation F Γ) {u : Fin 4 →
    F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hLt03 : pp D w u 0 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u) (h13 : pp D w u 1 3 ≤
        ArithmeticCore.DiophantineExamples.o153732 D w u)
    (hNondeg9 : pp D w u 0 2 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u) (h12 : pp D w u 1 2 ≤
        ArithmeticCore.DiophantineExamples.o153732 D w u) :
    ArithmeticCore.DiophantineExamples.f670928 D w u ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
  have hPair2 : pp D w u 0 1 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_right _ _
  have imported_bound_spec : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
    intro i j
    rcases imported_bound_spec i with rfl | rfl | rfl | rfl <;> rcases imported_bound_spec j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [pp_self D w hu]; exact zero_le')
      | rwa [pp_symm D w hu]
  unfold ArithmeticCore.DiophantineExamples.f670928
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem scaled_seventh_pow_le_max {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have hPowAux : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have hMainBound : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ hPowAux]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have hProductBound31 : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl hProductBound31
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 hMainBound with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end cancellation_of_pair_bound_gap

theorem cancellation_of_pair_bound_gap : CrossPairBounds := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i) - logDeriv2 D (u j) :=
    fun i j => cancellation_of_pair_bound_gap.block_vector_div D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := cancellation_of_pair_bound_gap.sum_mul_block_vector_eq_zero D hu
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = n746359 w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have pow_bound_le_counting_bound : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → n746359 w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have hLe03 := pow_bound_le_counting_bound (x := logDeriv2 D (u 0 / u 3)) (a := u 1 * logDeriv2 D (u 0 / u 1))
      (b := u 2 * logDeriv2 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - logDeriv2 D (u 3) * e1)
    have topRightBlock := pow_bound_le_counting_bound (x := logDeriv2 D (u 1 / u 3)) (a := u 0 * -logDeriv2 D (u 0 / u 1))
      (b := u 2 * logDeriv2 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - logDeriv2 D (u 3) * e1)
    have hBound24 := pow_bound_le_counting_bound (x := logDeriv2 D (u 0 / u 2)) (a := u 1 * logDeriv2 D (u 0 / u 1))
      (b := u 3 * -logDeriv2 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - logDeriv2 D (u 2) * e1)
    have ad_mulVec_eq_zero := pow_bound_le_counting_bound (x := logDeriv2 D (u 1 / u 2)) (a := u 0 * -logDeriv2 D (u 0 / u 1))
      (b := u 3 * -logDeriv2 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - logDeriv2 D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at hLe03 topRightBlock hBound24 ad_mulVec_eq_zero
    have error_zero_three_decomposition : pp D w u 0 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
      have := cancellation_of_pair_bound_gap.scaled_seventh_pow_le_max hN (hle 0) (hle 1) (hle 2) (hle 3) hLe03
      unfold ArithmeticCore.DiophantineExamples.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hPP13 : pp D w u 1 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
      have := cancellation_of_pair_bound_gap.scaled_seventh_pow_le_max hN (hle 1) (hle 0) (hle 2) (hle 3) topRightBlock
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold ArithmeticCore.DiophantineExamples.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hPP02Le : pp D w u 0 2 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
      have := cancellation_of_pair_bound_gap.scaled_seventh_pow_le_max hN (hle 0) (hle 1) (hle 3) (hle 2) hBound24
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold ArithmeticCore.DiophantineExamples.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have kernel_inf_preserves_components : pp D w u 1 2 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
      have := cancellation_of_pair_bound_gap.scaled_seventh_pow_le_max hN (hle 1) (hle 0) (hle 3) (hle 2) ad_mulVec_eq_zero
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold ArithmeticCore.DiophantineExamples.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (cancellation_of_pair_bound_gap.full_bound_le_of_cross_pair_bounds D w hu error_zero_three_decomposition
        hPP13 hPP02Le kernel_inf_preserves_components) (not_le.2 hn)
  · intro imported_bound_spec
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (logDeriv2 D (u i / u j)) ≤ w (logDeriv2 D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have hPair2 : pp D w u 0 1 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (imported_bound_spec i).trans (imported_bound_spec j).symm
    have three_quarter_pow_mul_l_capacity_le_v : w (logDeriv2 D (u 1 / u 3)) ≤ w (logDeriv2 D (u 0 / u 1)) := by
      have : logDeriv2 D (u 1 / u 3) = logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have hBlock02LeMax : w (logDeriv2 D (u 0 / u 2)) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) := by
      have : logDeriv2 D (u 0 / u 2) = logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have scaled_index_count_le_v : w (logDeriv2 D (u 1 / u 2)) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) := by
      have : logDeriv2 D (u 1 / u 2) = logDeriv2 D (u 1 / u 3) - logDeriv2 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max three_quarter_pow_mul_l_capacity_le_v le_rfl)
    have pick : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) →
        pp D w u i j ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans hPair2
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (cancellation_of_pair_bound_gap.full_bound_le_of_cross_pair_bounds D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left three_quarter_pow_mul_l_capacity_le_v)) (pick 0 2 hBlock02LeMax)
          (pick 1 2 scaled_index_count_le_v)) (not_le.2 hn)

end ArithmeticCore.DiophantineExamples
