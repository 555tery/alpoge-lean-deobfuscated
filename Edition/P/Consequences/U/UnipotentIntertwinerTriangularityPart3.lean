/- Reading edition
For odd primes p, matrices over ℤ/p commuting up to sign or scalar with unipotent upper
triangular matrices are forced upper triangular with related diagonal entries, applied to
conjugated intertwiners.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd two_pos h'
  omega

private lemma upper_triangular_of_signed_unipotent_commute {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {P : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε₁ ε₂ r₁ r₂ n₁ n₂ : ZMod p}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hr : r₁ * n₂ = r₂ * n₁) (hr₁ : r₁ ≠ 0)
    (hP : P.det ≠ 0) (h : ε₁ • (P * !![1, r₁; 0, 1]) = ε₂ • (!![1, r₂; 0, 1] * P)) :
    P 1 0 = 0 ∧ P 0 0 * n₁ = P 1 1 * n₂ := by
  have h2 := two_ne_zero_zmod hp
  have hTopLeft := congrFun (congrFun h 0) 0
  have hEntry01 := congrFun (congrFun h 0) 1
  have hEntry2 := congrFun (congrFun h 1) 0
  have hPowEq := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hTopLeft hEntry01 hEntry2 hPowEq
  rw [Matrix.det_fin_two] at hP
  have target_matches : ε₂ = ε₁ → ε₁ ≠ 0 → P 1 0 = 0 ∧ P 0 0 * n₁ = P 1 1 * n₂ := by
    intro hEpsLe6 hε0
    rw [hEpsLe6] at hEntry01 hPowEq
    have hAux2 : P 1 0 = 0 := by
      have : ε₁ * (P 1 0 * r₁) = 0 := by linear_combination hPowEq
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hε0
      · exact (mul_eq_zero.1 h).resolve_right hr₁
    refine ⟨hAux2, ?_⟩
    have k : ε₁ * (P 0 0 * r₁ - r₂ * P 1 1) = 0 := by linear_combination hEntry01
    have k' : P 0 0 * r₁ = r₂ * P 1 1 := by
      have := (mul_eq_zero.1 k).resolve_left hε0
      linear_combination this
    apply mul_left_cancel₀ hr₁
    linear_combination n₁ * k' - P 1 1 * hr
  have of_equiv2 : ε₂ = -ε₁ → ε₁ * ε₁ = 1 → False := by
    intro hEpsLe6 hsq
    rw [hEpsLe6] at hTopLeft hEntry2 hPowEq
    have hIterLe4 : P 1 0 = 0 := by
      have : 2 * P 1 0 = 0 := by linear_combination ε₁ * hEntry2 - 2 * P 1 0 * hsq
      exact (mul_eq_zero.1 this).resolve_left h2
    have hAZero3 : P 0 0 = 0 := by
      have : 2 * P 0 0 = 0 := by linear_combination ε₁ * hTopLeft - 2 * P 0 0 * hsq - ε₁ * ε₁ * r₂ * hIterLe4
      exact (mul_eq_zero.1 this).resolve_left h2
    have hAOne4 : P 1 1 = 0 := by
      have : 2 * P 1 1 = 0 := by linear_combination ε₁ * hPowEq - 2 * P 1 1 * hsq - ε₁ * ε₁ * r₁ * hIterLe4
      exact (mul_eq_zero.1 this).resolve_left h2
    apply hP
    rw [hAZero3, hIterLe4, hAOne4]
    ring
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · exact target_matches rfl one_ne_zero
  · exact (of_equiv2 rfl (by ring)).elim
  · exact (of_equiv2 (by ring) (by ring)).elim
  · exact target_matches rfl (neg_ne_zero.2 one_ne_zero)

private lemma upper_triangular_scalar_diag_of_commute {p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε r c : ZMod p} (hε : ε ≠ 0) (hr : r ≠ 0)
    (h : (ε • !![1, r; 0, 1]) * A = c • (A * (ε • !![1, r; 0, 1]))) :
    A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  have hTopLeft := congrFun (congrFun h 0) 0
  have hEntry01 := congrFun (congrFun h 0) 1
  have hEntry2 := congrFun (congrFun h 1) 0
  have hPowEq := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hTopLeft hEntry01 hEntry2 hPowEq
  have basis_none : A 0 0 + r * A 1 0 = c * A 0 0 := mul_left_cancel₀ hε (by linear_combination hTopLeft)
  have zmod2_eq_zero_or_one : A 0 1 + r * A 1 1 = c * (A 0 0 * r + A 0 1) :=
    mul_left_cancel₀ hε (by linear_combination hEntry01)
  have basis_some : A 1 0 = c * A 1 0 := mul_left_cancel₀ hε (by linear_combination hEntry2)
  have hULM : A 1 1 = c * (A 1 0 * r + A 1 1) := mul_left_cancel₀ hε (by linear_combination hPowEq)
  by_cases hc : c = 1
  · subst hc
    have hIterLe4 : A 1 0 = 0 := by
      have : r * A 1 0 = 0 := by linear_combination basis_none
      exact (mul_eq_zero.1 this).resolve_left hr
    refine ⟨hIterLe4, ?_⟩
    have : r * (A 0 0 - A 1 1) = 0 := by linear_combination -zmod2_eq_zero_or_one
    linear_combination (mul_eq_zero.1 this).resolve_left hr
  · have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
    have hIterLe4 : A 1 0 = 0 := by
      have : (c - 1) * A 1 0 = 0 := by linear_combination -basis_some
      exact (mul_eq_zero.1 this).resolve_left hc'
    have hAZero3 : A 0 0 = 0 := by
      have : (c - 1) * A 0 0 = 0 := by linear_combination -basis_none + r * hIterLe4
      exact (mul_eq_zero.1 this).resolve_left hc'
    have hAOne4 : A 1 1 = 0 := by
      have : (c - 1) * A 1 1 = 0 := by linear_combination -hULM - c * r * hIterLe4
      exact (mul_eq_zero.1 this).resolve_left hc'
    exact ⟨hIterLe4, hAZero3.trans hAOne4.symm⟩

theorem conjugated_intertwiner_upper_triangular {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {ψ M₁ M₂ g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε₁ ε₂ r₁ r₂ n₁ n₂ : ZMod p}
    (hg₁ : g₁.det = 1) (hg₂ : g₂.det = 1) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hM₁ : M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹))
    (hM₂ : M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹))
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hr : r₁ * n₂ = r₂ * n₁) (hr₁ : r₁ ≠ 0) (hψ : ψ.det ≠ 0)
    (hc : IntertwinesOrScalesTracelessPart ψ M₁ M₂) :
    (g₂⁻¹ * ψ * g₁) 1 0 = 0 ∧ (g₂⁻¹ * ψ * g₁) 0 0 * n₁ = (g₂⁻¹ * ψ * g₁) 1 1 * n₂ := by
  have hu₁ : IsUnit g₁.det := by rw [hg₁]; exact isUnit_one
  have hu₂ : IsUnit g₂.det := by rw [hg₂]; exact isUnit_one
  have conj : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), X * M₁ = M₂ * X →
      ε₁ • ((g₂⁻¹ * X * g₁) * !![1, r₁; 0, 1]) = ε₂ • (!![1, r₂; 0, 1] * (g₂⁻¹ * X * g₁)) := by
    intro X hX
    have := congrArg (fun Y => g₂⁻¹ * Y * g₁) hX
    simp only [hM₁, hM₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu₁, Matrix.nonsing_inv_mul_cancel_left _ _ hu₂,
      Matrix.mul_one] at this ⊢
    exact this
  have hDetAux4 : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), (g₂⁻¹ * X * g₁).det = X.det := by
    intro X
    have h₂ := Matrix.det_nonsing_inv_mul_det g₂ hu₂
    rw [hg₂, mul_one] at h₂
    rw [Matrix.det_mul, Matrix.det_mul, hg₁, h₂, mul_one, one_mul]
  rcases hc with h₁ | ⟨hMSq, c, hc⟩
  · exact upper_triangular_of_signed_unipotent_commute hp hε₁ hε₂ hr hr₁ (by rw [hDetAux4]; exact hψ) (conj ψ h₁)
  have hH := upper_triangular_of_signed_unipotent_commute hp hε₁ hε₂ hr hr₁
    (by rw [hDetAux4, Matrix.det_one]; exact one_ne_zero)
    (conj 1 (by rw [Matrix.one_mul, Matrix.mul_one, hMSq]))
  have hε0 : ε₁ ≠ 0 := by
    rcases hε₁ with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.2 one_ne_zero
  have hL : g₁⁻¹ * (M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1)) * g₁ =
      (ε₁ • !![1, r₁; 0, 1]) * ((2 : ZMod p) • (g₁⁻¹ * ψ * g₁) - ψ.trace • 1) := by
    rw [hM₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hu₁,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu₁]
  have hR : g₁⁻¹ * (c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁)) * g₁ =
      c • (((2 : ZMod p) • (g₁⁻¹ * ψ * g₁) - ψ.trace • 1) * (ε₁ • !![1, r₁; 0, 1])) := by
    rw [hM₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.one_mul, Matrix.nonsing_inv_mul _ hu₁,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu₁]
  have hQ := upper_triangular_scalar_diag_of_commute hε0 hr₁ (by rw [← hL, ← hR, hc])
  have hPQ : g₂⁻¹ * ψ * g₁ = (g₂⁻¹ * 1 * g₁) * (g₁⁻¹ * ψ * g₁) := by
    simp only [Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu₁]
  have h2 := two_ne_zero_zmod hp
  generalize g₁⁻¹ * ψ * g₁ = Q at hQ hPQ
  generalize g₂⁻¹ * 1 * g₁ = H at hH hPQ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, mul_one] at hQ
  have hQPowLe : Q 1 0 = 0 := (mul_eq_zero.1 hQ.1).resolve_left h2
  have quadratic_limit_of_bounded_defect : Q 0 0 = Q 1 1 := mul_left_cancel₀ h2 (by linear_combination hQ.2)
  rw [hPQ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · linear_combination Q 0 0 * hH.1 + H 1 1 * hQPowLe
  · linear_combination Q 0 0 * hH.2 + H 0 1 * n₁ * hQPowLe - Q 0 1 * n₂ * hH.1 + H 1 1 * n₂ * quadratic_limit_of_bounded_defect

end ArithmeticResults
