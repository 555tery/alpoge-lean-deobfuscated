/- Reading edition
Computes low Taylor coefficients of shifted stage polynomials to bound root differences
from below at nonarchimedean places, proving the root-gap step.
-/

import P.GeometricBounds.S.SharpnessExamplesAssembly
import P.GeometricBounds.N.NonarchimedeanRootBounds

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

namespace RootGapLowerBound

variable {K : Type} [Field K]

theorem coeff_one_linear_pow (b c : K) (m : ℕ) :
    ((C b + C c * X) ^ (m + 1)).coeff 1 = (m + 1) * c * b ^ m := by
  have h := coeff_derivative ((C b + C c * X) ^ (m + 1)) 0
  rw [coeff_zero_eq_eval_zero, derivative_pow_succ] at h
  simp at h
  linear_combination -h

theorem coeff_two_linear_pow (b c : K) (m : ℕ) :
    2 * ((C b + C c * X) ^ (m + 2)).coeff 2 = (m + 2) * (m + 1) * c ^ 2 * b ^ m := by
  have h := coeff_derivative ((C b + C c * X) ^ (m + 1 + 1)) 1
  have e : derivative ((C b + C c * X) ^ (m + 1 + 1)) = C ((m + 2) * c) * (C b + C c * X) ^ (m + 1) := by
    rw [derivative_pow_succ]
    simp only [derivative_C, derivative_C_mul_X, zero_add, Nat.cast_add, Nat.cast_one, map_add,
      map_mul, map_natCast, map_one, map_ofNat]
    ring
  rw [e, coeff_C_mul, coeff_one_linear_pow] at h
  push_cast at h
  linear_combination -h

theorem taylor_coeff_identity (k : ℕ) (a u x : K) (hx : x ^ (k + 3) + (a + u * x) ^ (k + 2) = 0) (g : K[X])
    (hg : g = (X ^ (k + 3) + (C a + C u * X) ^ (k + 2)).comp (X + C x)) :
    (k + 2) * (k + 3) * a ^ 2 * x ^ (k + 2) =
      2 * x * (a + u * x) ^ 2 * g.coeff 2 - 2 * (k + 2) * (u * x) * (a + u * x) * g.coeff 1 := by
  have e : g = (C x + C 1 * X) ^ (k + 1 + 2) + (C (a + u * x) + C u * X) ^ (k + 2) := by
    rw [hg]
    simp only [add_comp, pow_comp, X_comp, C_comp, mul_comp, map_add, map_mul, map_one]
    ring
  have h₁ : g.coeff 1 = (k + 3) * x ^ (k + 2) + (k + 2) * u * (a + u * x) ^ (k + 1) := by
    rw [e, coeff_add, coeff_one_linear_pow x 1 (k + 2), coeff_one_linear_pow _ u (k + 1)]
    push_cast
    ring
  have h₂ : 2 * g.coeff 2 = (k + 3) * (k + 2) * x ^ (k + 1) + (k + 2) * (k + 1) * u ^ 2 * (a + u * x) ^ k := by
    rw [e, coeff_add, mul_add, coeff_two_linear_pow, coeff_two_linear_pow]
    push_cast
    ring
  linear_combination -(x * (a + u * x) ^ 2) * h₂ + 2 * (k + 2) * (u * x) * (a + u * x) * h₁ +
    (k + 2) * (k + 3) * u ^ 2 * x * hx

variable {w : AbsoluteValue K ℝ}

theorem le_one_of_pow_add_affine_pow_eq_zero (hw : IsNonarchimedean w) {n : ℕ} {a u x : K} (ha : w a ≤ 1) (hu : w u ≤ 1)
    (hx : x ^ (n + 1) + (a + u * x) ^ n = 0) : w x ≤ 1 := by
  by_contra! h
  have h₁ : w (a + u * x) ≤ w x := (hw _ _).trans (max_le (ha.trans h.le)
    (by rw [map_mul]; exact mul_le_of_le_one_left (w.nonneg _) hu))
  have h₂ : w x ^ (n + 1) ≤ w x ^ n := by
    rw [← map_pow, eq_neg_of_add_eq_zero_left hx, AbsoluteValue.map_neg, map_pow]
    exact pow_le_pow_left₀ (w.nonneg _) h₁ n
  exact absurd h₂ (not_le.mpr (pow_lt_pow_right₀ h n.lt_succ_self))

theorem root_gap_lower_bound_place (hw : IsNonarchimedean w) (k : ℕ) {a u : K} (ha : w a ≤ 1) (hu : w u ≤ 1) {α : Fin (k + 3) → K}
    (hf : X ^ (k + 3) + (C a + C u * X) ^ (k + 2) = ∏ i, (X - C (α i))) :
    w ((k + 2) * (k + 3) * a ^ 2 * (a ^ (k + 2)) ^ (k + 2)) ≤ absoluteDiameter w α := by
  have hRoot5 : ∀ i, α i ^ (k + 3) + (a + u * α i) ^ (k + 2) = 0 := fun i => by
    have h := congrArg (eval (α i)) hf
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at h
    simpa using h
  have hBase4 : ∀ i, w (α i) ≤ 1 := fun i => le_one_of_pow_add_affine_pow_eq_zero hw ha hu (hRoot5 i)
  have hT : ∀ i, w (α i - α 0) ≤ min (absoluteDiameter w α) 1 := fun i => le_min
    (le_ciSup (f := fun p : Fin (k + 3) × Fin (k + 3) => w (α p.1 - α p.2)) (Finite.bddAbove_range _) (i, 0))
    ((sub_le_max hw _ _).trans (max_le (hBase4 i) (hBase4 0)))
  have hg : ∏ i, (X - C (α i - α 0)) = (X ^ (k + 3) + (C a + C u * X) ^ (k + 2)).comp (X + C (α 0)) := by
    rw [hf, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp, map_sub]
    ring
  have hc : ∀ j < k + 3, w ((∏ i, (X - C (α i - α 0))).coeff j) ≤ absoluteDiameter w α := fun j hj =>
    ((prod_coeff_bound_small hw _ (min_le_right _ _) hT Finset.univ j).2 (by simpa using hj)).trans
      (min_le_left _ _)
  have hEstimate20 : ∀ m : ℕ, w m ≤ 1 := fun m => by exact_mod_cast intCast_le_one2 hw m
  have hmul : ∀ {b c : K}, w b ≤ 1 → w c ≤ 1 → w (b * c) ≤ 1 := fun hb hc => by
    rw [map_mul]; exact (mul_le_of_le_one_left (w.nonneg _) hb).trans hc
  have huSpec : w (u * α 0) ≤ 1 := hmul hu (hBase4 0)
  have hy : w (a + u * α 0) ≤ 1 := (hw _ _).trans (max_le ha huSpec)
  have hLow4 : w (a ^ (k + 2)) ≤ w (α 0) := by
    have h := congrArg (fun p => w (eval 0 p)) hf
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_mul, mul_zero, add_zero, eval_prod, eval_sub, zero_sub,
      map_prod, AbsoluteValue.map_neg, zero_pow (Nat.succ_ne_zero (k + 2)), zero_add] at h
    rw [h, Fin.prod_univ_succ]
    exact mul_le_of_le_one_right (w.nonneg _) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun _ _ => hBase4 _)
  have hMainBound : w ((k + 2) * (k + 3) * a ^ 2 * α 0 ^ (k + 2)) ≤ absoluteDiameter w α := by
    rw [taylor_coeff_identity k a u (α 0) (hRoot5 0) _ hg]
    refine (sub_le_max hw _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · refine (mul_le_of_le_one_left (w.nonneg _) ?_).trans (hc 2 (by omega))
      rw [sq]
      exact hmul (hmul (by exact_mod_cast hEstimate20 2) (hBase4 0)) (hmul hy hy)
    · refine (mul_le_of_le_one_left (w.nonneg _) ?_).trans (hc 1 (by omega))
      exact hmul (hmul (by exact_mod_cast hEstimate20 (2 * (k + 2))) huSpec) hy
  refine le_trans ?_ hMainBound
  rw [map_mul _ _ (_ ^ _), map_mul _ _ (α 0 ^ _), map_pow, map_pow _ (α 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w.nonneg _) hLow4 _) (w.nonneg _)

end RootGapLowerBound

theorem root_gap_step : RootGapStep := by
  intro _ _ n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨(k + 2) * (k + 3) * ((k + 2) ^ (k + 2)) ^ 2 * (((k + 2) ^ (k + 2)) ^ (k + 2)) ^ (k + 2), by positivity,
    fun E _ _ u α w hu hf => ?_⟩
  have hw : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
  have ha : w.1 (((k + 2 : ℕ) : E) ^ (k + 2)) ≤ 1 := by
    exact_mod_cast intCast_le_one2 hw (((k + 2) ^ (k + 2) : ℕ) : ℤ)
  have h := RootGapLowerBound.root_gap_lower_bound_place hw k ha hu hf
  push_cast at h ⊢
  exact h

end ArithmeticCore.MilnorWood2.AbcCriteria
