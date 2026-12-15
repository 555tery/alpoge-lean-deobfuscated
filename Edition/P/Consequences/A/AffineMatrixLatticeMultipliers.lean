/- Reading edition
Shows that compatible integer matrices induce nonzero lattice multipliers, describes their
action on torsion representatives and proves multiplicativity under composition.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma mem_period_pair_lattice_iff {τ : ℍ} {x : ℂ} :
    x ∈ (periodPairOf τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [periodPairOf]

private lemma automorphy_factor_ne_zero (hX : IsMobiusTransform X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have hImEq := congrArg Complex.im h
  have hTailBound := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at hImEq
  have hc : X 1 0 = 0 := by
    rcases hImEq with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using hTailBound
  have hDetAux4 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at hDetAux4
  simp at hDetAux4

private lemma det_quotient_eq_first_column2 (hX : IsMobiusTransform X τ₁ τ₂) :
    detAutomorphyQuotient X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detAutomorphyQuotient, div_eq_iff (automorphy_factor_ne_zero hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma det_quotient_mul_tau2 (hX : IsMobiusTransform X τ₁ τ₂) :
    detAutomorphyQuotient X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detAutomorphyQuotient, div_mul_eq_mul_div, div_eq_iff (automorphy_factor_ne_zero hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem det_automorphy_quotient_ne_zero (hX : IsMobiusTransform X τ₁ τ₂) : detAutomorphyQuotient X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (automorphy_factor_ne_zero hX)

theorem det_quotient_mem_multipliers (hX : IsMobiusTransform X τ₁ τ₂) :
    detAutomorphyQuotient X τ₁ ∈ multiplierSubgroup (periodPairOf τ₁) (periodPairOf τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := mem_period_pair_lattice_iff.1 hω
  refine mem_period_pair_lattice_iff.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * det_quotient_eq_first_column2 hX - (n : ℂ) * det_quotient_mul_tau2 hX

theorem det_quotient_torsion_congr (hX : IsMobiusTransform X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    detAutomorphyQuotient X τ₁ * torsionPoint p v τ₁ -
      torsionPoint p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (periodPairOf τ₂).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v with hw
  have h0 : ((X 0 0 * (v 0).val + X 0 1 * (v 1).val : ℤ) : ZMod p) = (((w 0).val : ℤ) : ZMod p) := by
    simp [hw]
  have h1 : ((X 1 0 * (v 0).val + X 1 1 * (v 1).val : ℤ) : ZMod p) = (((w 1).val : ℤ) : ZMod p) := by
    simp [hw]
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have hCastK := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' hCastK
  refine mem_period_pair_lattice_iff.2 ⟨-k₀, k₁, ?_⟩
  rw [torsionPoint, torsionPoint, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * hCastK - ((v 0).val : ℂ) * det_quotient_eq_first_column2 hX +
    ((v 1).val : ℂ) * det_quotient_mul_tau2 hX

theorem affine_compatible_mul (h₁ : IsMobiusTransform X τ₁ τ₂) (h₂ : IsMobiusTransform X' τ₂ τ₃) : IsMobiusTransform (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem det_automorphy_quotient_mul (h₁ : IsMobiusTransform X τ₁ τ₂) :
    detAutomorphyQuotient (X' * X) τ₁ = detAutomorphyQuotient X' τ₂ * detAutomorphyQuotient X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [detAutomorphyQuotient, detAutomorphyQuotient, detAutomorphyQuotient, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end ArithmeticResults.DegreeTheory
