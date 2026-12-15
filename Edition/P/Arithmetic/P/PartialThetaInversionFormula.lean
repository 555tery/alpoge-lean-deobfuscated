/- Reading edition
Proves the inversion formula for partial theta functions over residue classes by relating
them to the Jacobi theta function and applying its modular transformation with careful
complex power manipulations.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Complex Real

namespace PartialThetaInversion

private lemma mul_cpow_of_pos {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((x : ℂ) * z) ^ w = (x : ℂ) ^ w * z ^ w := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx' hz), log_ofReal_mul hx hz, ofReal_log hx.le, add_mul,
    Complex.exp_add, ← cpow_def_of_ne_zero hx', ← cpow_def_of_ne_zero hz]

private lemma sqrt_factor_cpow (M : ℕ) [NeZero M] {τ : ℂ} (hτ : τ ≠ 0) :
    (-I * τ) ^ (1 / 2 : ℂ) = (Real.sqrt M : ℂ) * (-I * (τ / M)) ^ (1 / 2 : ℂ) := by
  have hMPos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hz : -I * (τ / M) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hτ hM)
  have hsplit : -I * τ = ((M : ℝ) : ℂ) * (-I * (τ / M)) := by
    push_cast
    field_simp
  rw [hsplit, mul_cpow_of_pos hMPos hz, Real.sqrt_eq_rpow, ofReal_cpow hMPos.le]
  push_cast
  rfl

private lemma char_sum_partialTheta_eq_jacobiTheta (M : ℕ) [NeZero M] (r : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ t : ZMod M, ZMod.stdAddChar (r * t) * residueTheta M t τ =
      jacobiTheta₂ ((r.val : ℂ) / M) (τ / M) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hTau9 : 0 < (τ / M).im := by
    rw [div_natCast_im]
    exact div_pos hτ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  have hs : Summable (fun m : ℤ => cexp (π * I * τ * m ^ 2 / M)) := by
    refine ((summable_jacobiTheta₂_term_iff 0 (τ / M)).mpr hTau9).congr fun m => ?_
    rw [jacobiTheta₂_term]
    congr 1
    ring
  have hFourK : ∀ t : ZMod M, Summable (fun m : ℤ =>
      if (m : ZMod M) = t then cexp (π * I * τ * m ^ 2 / M) else 0) := fun t =>
    hs.norm.of_norm_bounded fun m => by split_ifs <;> simp
  unfold residueTheta
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun t _ => (hFourK t).mul_left _, jacobiTheta₂]
  refine tsum_congr fun m => ?_
  simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcast : r * (m : ZMod M) = (((r.val : ℤ) * m : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma partialTheta_inv_eq_jacobiTheta (M : ℕ) [NeZero M] (r : ZMod M) {τ : ℂ} (hτ : τ ≠ 0) :
    residueTheta M r (-1 / τ) = cexp (-π * I * (r.val : ℂ) ^ 2 / (M * τ)) *
      jacobiTheta₂ (-(r.val : ℂ) / τ) (-M / τ) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMz : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
  set g : ℤ → ℤ := fun j => (r.val : ℤ) + M * j with hg
  have hinj : Function.Injective g := fun a b hab => by
    simp only [hg, add_right_inj] at hab
    exact mul_left_cancel₀ hMz hab
  have hsupp : Function.support (fun m : ℤ =>
      if (m : ZMod M) = r then cexp (π * I * (-1 / τ) * m ^ 2 / M) else 0) ⊆ Set.range g := by
    intro m hm
    have hOneLe3 : (m : ZMod M) = r := by
      by_contra h
      exact hm (by simp [h])
    have hdvd : (M : ℤ) ∣ m - r.val := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa [ZMod.natCast_val] using hOneLe3.symm
    obtain ⟨j, hj⟩ := hdvd
    exact ⟨j, by simp only [hg]; linarith⟩
  unfold residueTheta
  rw [← hinj.tsum_eq hsupp, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hGMul : ((g j : ℤ) : ZMod M) = r := by simp [hg]
  simp only [hGMul, ite_true]
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp only [hg]
  push_cast
  field_simp
  ring

end PartialThetaInversion

open PartialThetaInversion in
theorem partial_theta_inversion : PartialThetaInversion := by
  intro M _ r τ hτ
  have hTauNonneg : τ ≠ 0 := fun h => by simp [h] at hτ
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hSqrtLe : (Real.sqrt M : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))))
  have hPowBound8 : (-I * (τ / M)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hTauNonneg hM) h.1
  rw [char_sum_partialTheta_eq_jacobiTheta M r hτ, partialTheta_inv_eq_jacobiTheta M r hTauNonneg,
    jacobiTheta₂_functional_equation ((r.val : ℂ) / M) (τ / M), sqrt_factor_cpow M hTauNonneg,
    show ((r.val : ℂ) / M) / (τ / M) = (r.val : ℂ) / τ by field_simp,
    show (-1 : ℂ) / (τ / M) = -M / τ by field_simp,
    show -(π : ℂ) * I * ((r.val : ℂ) / M) ^ 2 / (τ / M) = -π * I * (r.val : ℂ) ^ 2 / (M * τ) by
      field_simp,
    neg_div, jacobiTheta₂_neg_left]
  generalize (-I * (τ / M)) ^ (1 / 2 : ℂ) = s at hPowBound8 ⊢
  field_simp

end ArithmeticCore.ExtendedVars.RationalPlaces
