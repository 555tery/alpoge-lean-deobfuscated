/- Reading edition
Proves monotonicity of the size predicate in its bound, compares logarithmic height with
logarithmic size, and assembles numeric inequalities controlling exponential heights under
rescaling by a chain of bounds.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

namespace ProjectiveVarieties2.E.TransferLemmas3

theorem size_mono30 {L : Type} [Field L] {x : L} {H H' : ℝ} (l : H ≤ H') (h : Size2 H x) : Size2 H' x :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩

variable {d : ℕ} {K : Type} [Field K] [NumberField K]

theorem up (hBoundLemma2 : HeightScaleEstimates) {r M u : ℕ} {Δ : ℝ} (c : ℕ) (r1 : 1 ≤ r) (M0 : 0 < M) (D1 : 1 ≤ Δ) (du : d ≤ u) :
    Real.exp ((2 * r) ^ c * (1 + Real.log (M * d.factorial : ℕ) + Real.log Δ)) ≤ rowSchedule ((c + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) r (M * Δ) := by
  have hNPos4 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 M0
  have d1 : (1 : ℝ) ≤ d.factorial := Nat.one_le_cast.2 d.factorial_pos
  have H0 : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le hNPos4 D1
  rw [Nat.cast_mul, add_assoc, ← Real.log_mul (by positivity) (by positivity), mul_right_comm, mul_comm (M * Δ)]
  generalize (M : ℝ) * Δ = H at H0
  have s1 : d.factorial * H ≤ rowSchedule (u.factorial + 0 + 1) r H := by
    have a := (hBoundLemma2 0 0 _ 0 u.factorial H H r1 H0).2.1
    exact (mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le du)).trans a) (hBoundLemma2 0 0 _ 0 0 H H r1 H0).1 (by linarith) ((Nat.cast_nonneg _).trans a)).trans
      (hBoundLemma2 u.factorial 0 _ 0 0 H H r1 H0).2.2.2.1
  have hHAux7 := one_le_mul_of_one_le_of_one_le d1 H0
  exact (hBoundLemma2 c 0 _ 0 0 _ H r1 hHAux7).2.2.2.2.2.2.2.1.trans (((hBoundLemma2 (c + 1) _ _ _ 0 _ _ r1 hHAux7).2.2.1 le_rfl le_rfl s1).trans
    ((hBoundLemma2 (c + 1) (u.factorial + 0 + 1) _ _ 1 H H r1 H0).2.2.2.2.2.2.1 (one_mul _).ge).1)

theorem hAtomCount2 (sh : SizeHeightComparison) {x : K} {S : ℝ} (h : Size2 S x) : Height.logHeight₁ x ≤ 3 * (finrank ℚ K * Real.log S) := by
  obtain ⟨⟨t, t0, powActRingHom, i⟩, h⟩ := h
  have S1 : 1 ≤ S := (Nat.one_le_cast.2 t0).trans powActRingHom
  have a1 := (sh K (t * x)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul powActRingHom (h ι) (norm_nonneg _) (by linarith)⟩
  have a2 := (sh K t).2.1 S S1 ⟨by exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := K) (x := t), fun ι => by rwa [map_natCast, Complex.norm_natCast]⟩
  have a3 := Height.logHeight₁_mul_le (t : K)⁻¹ (t * x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 t0.ne'), Height.logHeight₁_inv] at a3
  rw [Real.log_mul (by positivity) (by positivity)] at a1
  linarith

theorem le_add_div_of_bounds {h S L L' t A J q Q w c c' : ℝ} (h1 : h ≤ c * L + S / (w + A * J * Q + A + 1)) (h2 : S ≤ A * (L' + J * t)) (hLogNonneg67 : 0 ≤ L') (l : L' ≤ L) (t0 : 0 ≤ t) (hANonneg16 : 0 ≤ A)
    (hJNonneg8 : 0 ≤ J) (hWNonneg27 : 0 ≤ w) (q0 : 0 < q) (genProd : q ≤ Q) (cc : c + 1 ≤ c') : h ≤ c' * L + t / q := by
  have hQZero2 : 0 < Q := q0.trans_le genProd
  have p : 0 ≤ A * J * Q := by positivity
  have a1 : t / Q ≤ t / q := div_le_div_of_nonneg_left t0 q0 genProd
  have a0 : 0 ≤ t / Q := by positivity
  have a2 : S / (w + A * J * Q + A + 1) ≤ L' + t / Q := by
    rw [div_le_iff₀ (by positivity)]
    have : A * (J * t) = t / Q * (A * J * Q) := by field_simp
    nlinarith [mul_nonneg hLogNonneg67 p, mul_nonneg hLogNonneg67 hWNonneg27, mul_nonneg a0 hWNonneg27, mul_nonneg a0 hANonneg16]
  nlinarith

theorem hundred_le_lam (sh : SizeHeightComparison) {σ : Type} (F : MvPolynomial σ K) : ∃ H : ℝ, 1 ≤ H ∧ ∀ α, Size2 H (F.coeff α) := by
  have p : 0 ≤ ∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) := by positivity
  refine ⟨∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) + 1, by linarith, fun α => size_mono30 ?_ (sh K _).1⟩
  by_cases m : α ∈ F.support
  · linarith [Finset.single_le_sum (f := fun α => Real.exp (Height.logHeight₁ (F.coeff α))) (fun _ _ => (Real.exp_pos _).le) m]
  · rw [notMem_support_iff.1 m, Height.logHeight₁_zero, Real.exp_zero]
    linarith

theorem fin {r u T m J c M : ℕ} {H H' Δ B h : ℝ} {hy : Fin T → ℝ} (r1 : 1 ≤ r) (hRLeU : r ≤ u) (hTLeU : T ≤ u) (H0 : 1 ≤ H) (H1 : 1 ≤ H') (D1 : 1 ≤ Δ) (hIndexJ : H ≤ H' ^ J)
    (hHyLe : ∀ i, hy i ≤ 3 * (r * Real.log (rowSchedule T r (H * Δ)))) (U : Real.exp ((2 * r) ^ (c + 1) * (1 + Real.log M + Real.log Δ)) ≤ B)
    (ht : h ≤ c * (1 + Real.log M + Real.log Δ) + (∑ i, hy i) / ((u + u * (3 * (u * (2 * u) ^ u)) * J * (2 * u) ^ m + u * (3 * (u * (2 * u) ^ u)) : ℕ) + 1)) :
    Real.exp h ≤ B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  have hLogNonneg67 := Real.log_nonneg D1
  have scaleChain : ∑ i, hy i ≤ (u * (3 * (u * (2 * u) ^ u)) : ℕ) * (1 + Real.log Δ + J * Real.log H') := by
    have a1 : Real.log (2 * (H * Δ)) ≤ 1 + Real.log Δ + J * Real.log H' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), ← Real.log_pow]
      linarith [Real.log_le_log (by positivity) hIndexJ, Real.log_two_lt_d9]
    have a2 : 0 ≤ Real.log (2 * (H * Δ)) := Real.log_nonneg (by nlinarith)
    have a3 : (2 * r) ^ T ≤ (2 * u) ^ u := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hTLeU)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hHyLe i).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul, rowSchedule, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul u, mul_assoc, mul_assoc, mul_assoc, Nat.cast_ofNat]
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right U (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at ht
  refine le_add_div_of_bounds ht scaleChain (by linarith) (by linarith [Real.log_natCast_nonneg M]) t0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_le.2 (Nat.pow_le_pow_left (by omega) _)) ?_
  exact_mod_cast (Nat.lt_pow_self (by omega)).le

theorem rowSchedule_exp_log_scaling {r m : ℕ} {B H' : ℝ} (r1 : 1 ≤ r) (H1 : 1 ≤ H') : rowSchedule m r (B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ))) = rowSchedule m r B * H' ∧
    1 ≤ Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  refine ⟨?_, Real.one_le_exp (by positivity)⟩
  rw [rowSchedule, rowSchedule, ← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]

end ProjectiveVarieties2.E.TransferLemmas3
