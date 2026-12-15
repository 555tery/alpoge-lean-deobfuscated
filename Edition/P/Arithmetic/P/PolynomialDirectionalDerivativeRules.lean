/- Reading edition
Proves arithmetic and substitution rules for polynomial directional derivatives and shows
how homogeneous evaluations and directional derivatives scale under simultaneous dilation.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem weight_target_add (x u : σ → F) (p q : MvPolynomial σ ℤ) : weightTarget x u (p + q) =
    weightTarget x u p + weightTarget x u q := by
  simp only [weightTarget, map_add, mul_add, Finset.sum_add_distrib]

theorem weightTarget_sub (x u : σ → F) (p q : MvPolynomial σ ℤ) : weightTarget x u (p - q) = weightTarget x u p - weightTarget x u q := by
  simp only [weightTarget, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem weight_target_mul (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    weightTarget x u (p * q) = weightTarget x u p * aeval x q + aeval x p * weightTarget x u q := by
  unfold weightTarget
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem weight_target_C (x u : σ → F) (c : ℤ) : weightTarget x u (C c) = 0 := by
  simp only [weightTarget, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem weight_target_X (x u : σ → F) (l : σ) : weightTarget x u (X l) = u l := by
  unfold weightTarget
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem weightTarget_X_pow_mul_coord (x u : σ → F) (b : σ) (e : ℕ) : weightTarget x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, weight_target_C]; simp
  | succ e ih =>
    rw [pow_succ, weight_target_mul, map_pow, aeval_X, weight_target_X]
    push_cast
    linear_combination x b * ih

theorem weightTarget_bind [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    weightTarget x u (bind₁ φ P) = weightTarget (fun a => aeval x (φ a)) (fun a => weightTarget x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, weight_target_C, weight_target_C]
  next p q hp hq => rw [map_add, weight_target_add, weight_target_add, hp, hq]
  next p n hp => rw [map_mul, weight_target_mul, weight_target_mul, hp, bind₁_X_right, weight_target_X, aeval_bind₁, aeval_X]

theorem aeval_smul_of_is_homogeneous6 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem weightTarget_smul_homogeneous {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    weightTarget (c • z) (c • u) r = c ^ m * weightTarget z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, weight_target_C, weight_target_C, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold weightTarget
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [aeval_smul_of_is_homogeneous6 h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
