/- Reading edition
Rewrites the recurrence characteristic polynomial in reversed form, proves it monic, and
deduces that each root is integral with every complex conjugate bounded by the coefficient
bound plus one.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

private theorem recurrence_root_norm_le {k H : ℕ} (a : Fin k → ℤ) (ha : ∀ i, |a i| ≤ H)
    (z : ℂ) (hz : z ^ k = ∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ)) : ‖z‖ ≤ H + 1 := by
  by_contra hlt
  push Not at hlt
  set r := ‖z‖ with hr
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hr1 : 1 < r := by linarith
  have hsum : r ^ k ≤ H * ∑ i ∈ Finset.range k, r ^ i := by
    calc r ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ)‖ := by rw [hz]
      _ ≤ ∑ i : Fin k, ‖(a i : ℂ) * z ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, (H : ℝ) * r ^ (i : ℕ) := by
          gcongr with i
          rw [norm_mul, norm_pow, ← hr, Complex.norm_intCast]
          gcongr
          exact_mod_cast ha i
      _ = H * ∑ i ∈ Finset.range k, r ^ i := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r ^ i) k]
  have hGeom := geom_sum_mul r k
  have hpos : 0 < r ^ k := pow_pos (by linarith) k
  have h1 : (r - 1) * r ^ k ≤ H * (r ^ k - 1) := by
    rw [← hGeom]
    have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ r - 1 by linarith)
    linarith
  nlinarith

private theorem recurrence_poly_eq_rev_form (N : ℕ) (c : Fin N → ℤ) :
    reverseStateCharacteristicPolynomial N c = X ^ N - ∑ i : Fin N, C (c (Fin.rev i)) * X ^ (i : ℕ) := by
  unfold reverseStateCharacteristicPolynomial
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm_apply])

private theorem recurrence_poly_monic (N : ℕ) (c : Fin N → ℤ) : (reverseStateCharacteristicPolynomial N c).Monic := by
  rw [recurrence_poly_eq_rev_form]
  exact monic_X_pow_sub (degree_sum_fin_lt _)

private theorem root_pow_eq_recurrence_sum {F : Type*} [Field F] {N : ℕ} (c : Fin N → ℤ)
    {x : F} (hx : aeval x (reverseStateCharacteristicPolynomial N c) = 0) :
    x ^ N = ∑ i : Fin N, ((c (Fin.rev i) : ℤ) : F) * x ^ (i : ℕ) := by
  rw [recurrence_poly_eq_rev_form] at hx
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, algebraMap_int_eq,
    Int.coe_castRingHom] at hx
  exact sub_eq_zero.mp hx

theorem recurrence_root_integral_bounded : CharRootIntegralHouseBoundSpec := by
  intro K _ _ N M c hc x hx
  refine ⟨⟨reverseStateCharacteristicPolynomial N c, recurrence_poly_monic N c, by simpa [aeval_def] using hx⟩, ?_⟩
  intro σ
  have h := congrArg σ (root_pow_eq_recurrence_sum c hx)
  simp only [map_pow, map_sum, map_mul, map_intCast] at h
  have hb := recurrence_root_norm_le (fun i => c (Fin.rev i)) (fun i => hc (Fin.rev i)) (σ x) h
  exact_mod_cast hb

end ArithmeticCore.Roth2.Subspace2
