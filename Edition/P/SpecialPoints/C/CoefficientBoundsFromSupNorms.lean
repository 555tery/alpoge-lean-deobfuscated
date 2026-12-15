/- Reading edition
Bounds coefficients of a multivariate complex polynomial by its maximum on polydisc tori
and deduces total degree and coefficient bounds from polynomial growth estimates.
-/

import Mathlib

set_option autoImplicit false
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open MvPolynomial Finset Filter
variable {σ : Type} [Fintype σ] {Q : MvPolynomial σ ℂ}

theorem norm_coeff_mul_le {ρ B : ℝ} (r : 0 ≤ ρ) (h : ∀ y : σ → ℂ, (∀ i, ‖y i‖ = ρ) → ‖eval y Q‖ ≤ B) {m} (u : m ∈ Q.support) :
    ‖Q.coeff m‖ * ρ ^ (∑ i, m i) ≤ B := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = Q.totalDegree + 1 := ⟨_, rfl⟩
  have M0 : M ≠ 0 := by omega
  obtain ⟨ζ, z⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M M0⟩
  have hNorm := z.norm'_eq_one M0
  have z0 := z.ne_zero M0
  have lt : ∀ m ∈ Q.support, ∀ i, m i < M := fun m u i => ((monomial_le_degreeOf i u).trans (degreeOf_le_totalDegree Q i)).trans_lt (by omega)
  have k : ∑ f ∈ Fintype.piFinset fun _ : σ => range M, eval (fun i => ρ * ζ ^ f i) Q * ∏ i, (ζ ^ m i)⁻¹ ^ f i =
      Q.coeff m * ∏ i, ((ρ : ℂ) ^ m i * M) := by
    simp only [eval_eq', sum_mul, mul_assoc, ← prod_mul_distrib]
    rw [sum_comm]
    simp only [← mul_sum, mul_pow, mul_assoc]
    rw [sum_eq_single_of_mem m u fun d v ne => ?_]
    · rw [← prod_univ_sum (fun _ => range M) fun i j => (ρ : ℂ) ^ m i * ((ζ ^ j) ^ m i * (ζ ^ m i)⁻¹ ^ j)]
      simp [z0, mul_comm, ← pow_mul]
    obtain ⟨i, e⟩ := Finsupp.ne_iff.1 ne
    rw [← prod_univ_sum (fun _ => range M) fun i j => (ρ : ℂ) ^ d i * ((ζ ^ j) ^ d i * (ζ ^ m i)⁻¹ ^ j), prod_eq_zero (mem_univ i), mul_zero]
    simp only [← mul_sum, pow_right_comm ζ _ (d i), ← mul_pow]
    rw [geom_sum_eq fun o => e (z.pow_inj (lt d v i) (lt m u i) ((mul_inv_eq_one₀ (pow_ne_zero _ z0)).1 o)), mul_pow, inv_pow, pow_right_comm,
      pow_right_comm ζ (m i), z.pow_eq_one]
    simp
  have := (congrArg norm k).ge.trans ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ B fun f _ => by
    simpa [hNorm] using h _ fun i => by simp [hNorm, r]))
  rw [prod_mul_distrib, prod_pow_eq_pow_sum] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 M0.bot_lt) (Fintype.card σ) : (0 : ℝ) < _)
  simpa [abs_of_nonneg r, mul_comm, mul_assoc, mul_left_comm] using this
theorem tagCoordMap {C : ℝ} {d : ℕ} (h : ∀ ρ, 1 ≤ ρ → ∀ y : σ → ℂ, (∀ i, ‖y i‖ = ρ) → ‖eval y Q‖ ≤ C * ρ ^ d) :
    Q.totalDegree ≤ d ∧ ∀ m ∈ Q.support, ‖Q.coeff m‖ ≤ C := ⟨Finset.sup_le fun m u => le_of_not_gt fun l => by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at l
  have p := norm_pos_iff.2 (mem_support_iff.1 u)
  obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop 1).and (eventually_gt_atTop (C / ‖Q.coeff m‖))).exists
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 l) p.le).trans (norm_coeff_mul_le (zero_le_one.trans r1) (h ρ r1) u)
  rw [pow_succ', ← mul_assoc] at this
  exact (le_of_mul_le_mul_right this (pow_pos (one_pos.trans_le r1) d)).not_gt ((div_lt_iff₀' p).1 r2),
  fun m u => by simpa using norm_coeff_mul_le zero_le_one (h 1 le_rfl) u⟩

end PureShimuraBounds2.FiniteGrowthAlgebra
