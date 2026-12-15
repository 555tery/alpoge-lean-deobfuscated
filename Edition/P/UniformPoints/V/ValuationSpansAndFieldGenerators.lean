/- Reading edition
Proves valuation bounds for linear spans, bounds transcendence degree by the number of
field generators, and derives algebraicity from scaled generators.
-/

import Mathlib
set_option autoImplicit false

namespace UniformPoints2.ValuationSpans
open IntermediateField Set
open Fintype (card)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K}

theorem div_mem_of_valuation_le {a b : K} (h : O.valuation a ≤ O.valuation b) : a / b ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
theorem scaled_ratio_pow_mul_mem_of_valuation_bounds {φ p p' X W u y : K} {A A' : O.ValueGroup} {c m δ l g : ℕ} (hXNeZero6 : X ≠ 0) (hWNeZero8 : W ≠ 0) (p0 : p ≠ 0) (hInvXMem2 : 1 / X ∈ O) (hy : y / X ∈ O)
    (h : O.valuation φ * A' ^ (l * (g + 1)) ≤ A ^ (l * (g + 1)) * O.valuation X ^ g) (a' : O.valuation (p' * (X ^ c * W ^ (m + (δ + 1)))) ≤ A')
    (a : A ≤ O.valuation (p * (X ^ c * W ^ m))) (hu : O.valuation u ≤ (O.valuation X)⁻¹ * O.valuation W ^ l) :
    φ * (p' / p) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * y ∈ O := by
  have h1 := ((mul_le_mul' le_rfl (pow_le_pow_left' a' _)).trans h).trans (mul_le_mul' (pow_le_pow_left' a _) le_rfl)
  simp only [← map_pow, ← map_mul, ← map_inv₀] at h1 hu
  convert mul_mem (mul_mem (mul_mem (div_mem_of_valuation_le h1) (pow_mem (div_mem_of_valuation_le hu) ((δ + 1) * (g + 1)))) hy) (pow_mem hInvXMem2 (δ * (g + 1))) using 1
  simp only [div_pow, mul_pow, inv_pow]
  field_simp
  ring
theorem valuation_mul_le_of_mem_span (o : ∀ c, algebraMap k K c ∈ O) {U : ι → K} {p g : K} {γ : O.ValueGroup} (h : ∀ a, O.valuation (p * U a) ≤ γ) (m : g ∈ Submodule.span k (range U)) : O.valuation (p * g) ≤ γ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact h a
  | zero => rw [mul_zero, map_zero]; exact zero_le
  | add a b _ _ p q => rw [mul_add]; exact Valuation.map_add_le _ p q
  | smul c a _ q =>
    rw [Algebra.smul_def, mul_left_comm, map_mul]
    exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).2 (o c)) q
theorem card_basis_le_generator_count [Fintype ι] {z : ι → K} (tb : IsTranscendenceBasis k z) {M : ℕ} {x : Fin M → K} (top : adjoin k (range x) = ⊤) : card ι ≤ M := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) K := isAlgebraic_adjoin_iff_top.1
    ⟨fun y => isAlgebraic_algebraMap (⟨y, top.ge mem_top⟩ : adjoin k (range x))⟩
  have := (tb.cardinalMk_eq_trdeg.trans_le (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (range x))).trans Cardinal.mk_range_le
  simpa using this

theorem scale2 {S : Set K} (h : 1 ∈ S) (a b : ℕ) : Submodule.span k S ^ a ≤ Submodule.span k S ^ (a + b) :=
  pow_le_pow_right' (Submodule.one_le.2 (Submodule.subset_span h)) le_self_add
theorem is_algebraic_of_scaled_generators {x : ι → K} (top : adjoin k (range x) = ⊤) (x1 : 1 ∈ range x) {h : K} (h0 : h ≠ 0) (al : ∀ a, IsAlgebraic k (h * x a)) (y : K) : IsAlgebraic k y := by
  obtain ⟨a₀, e⟩ := x1
  have a0 := al a₀
  rw [e, mul_one] at a0
  have : adjoin k (range x) ≤ algebraicClosure k K := adjoin_le_iff.2 (range_subset_iff.2 fun a =>
    mem_algebraicClosure_iff.2 (inv_mul_cancel_left₀ h0 (x a) ▸ a0.inv.mul (al a)))
  exact mem_algebraicClosure_iff.1 (this (top.ge mem_top))

end UniformPoints2.ValuationSpans
