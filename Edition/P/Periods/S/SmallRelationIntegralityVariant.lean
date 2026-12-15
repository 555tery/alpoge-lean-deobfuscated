/- Reading edition
Shows that a function with a small homogeneous relation, whose form is a square multiple
of the symplectic form, has values that are integral in a local ring after dividing by a
generator power.
-/

import P.Periods.T.ThetaProductIdentitiesAndGenerators

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : RealCoordinatePair (Fin h)}
  {B B' : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h) → ℝ} {F G : RealCoordinatePair (Fin h) →
    ℂ} {v w : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h)}

theorem IntegralQuasiPeriodicFunction.div_mem_regularSubalgebra [IsLocalRing R] (hF : IntegralQuasiPeriodicFunction W R r t B F) (hW : IsPeriodMatrix W)
    (b : HasIntegralThetaValues2 r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * symplecticPairing3 a c)
    (hz : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : RealCoordinatePair (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) :=
    ⟨_, rfl⟩
  have holomorphic : IsThetaForm W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.isThetaForm hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, period_map_smul, Prod.smul_fst, complexify_vector_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, signedLatticeTranslate (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G :=
    fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • integerToRealPair (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) =
      r ^ 2 • integerToRealPair l := by
      rw [lattice_cast_zsmul, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul,
        inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • integerToRealPair l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = symplecticPairing3
      (integerToRealPair (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, lattice_cast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left,
        symplectic_smul_left, symplectic_smul_right]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [signedLatticeTranslate, hG, Pi.smul_apply, smul_eq_mul, twisted_translate, smul_add,
      Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← exp_pi_i_int, ex_pow_nat_eq_ex_mul, ← mul_assoc, ← exp_pi_i_add,
      exp_pi_i_eq_of_add_two_int (t := 0) (k * (l.1 ⬝ᵥ l.2)), exp_pi_i_zero,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (sum_torsion_fourier_sum (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by
      rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by
    simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := exists_eq_smul_translate hW holomorphic period c
  obtain ⟨l, y, hy, one⟩ := b.exists_inverse_theta_translate2 (torsion_point_is_torsion c)
  have u : isTorsionPair (scaledLatticePoint r l) := isTorsionPair_inv_smul (lattice_cast_is_torsion l) r₀
  have h₁ : torsionFourierSum c G (scaledLatticePoint r l) ∈ R := by
    rw [torsionFourierSum, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by
      simpa using b.expPi_sym_rational_mem (torsion_point_is_torsion c)
        (lattice_cast_is_torsion _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((integerRepresentatives d).1 ⬝ᵥ (integerRepresentatives d).2 : ℤ))
        (R.mul_mem (by
          simpa using b.expPi_sym_rational_mem (lattice_cast_is_torsion _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • integerRepresentatives d) using 2
    rw [scaledLatticePoint, scaledLatticePoint, lattice_cast_add, lattice_cast_zsmul, Int.cast_natCast, pow_succ r j,
      Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem
    (R.mul_mem (R.mul_mem hy (b.expPi_sym_rational_mem (torsion_point_is_torsion c) u
    (-1))) h₁)
    (b.div_mem_of_generates_pow hW hr hz j (integerRepresentatives c)) using 1
  have h₂ : expPiI ((-1 : ℤ) * symplecticPairing3 (boundedToRealPair c) (scaledLatticePoint r l)) * expPiI
    ((1 : ℝ) * symplecticPairing3 (boundedToRealPair c) (scaledLatticePoint r l)) = 1 := by
    simp [← exp_pi_i_add, exp_pi_i_zero]
  rw [ha, scaledTwistedTheta,
    show scaledLatticePoint (r ^ 2 * r ^ j) (integerRepresentatives c) = boundedToRealPair c
    from (torsion_point_eq_inv_smul_lattice c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize twisted_translate 1 (boundedToRealPair c) (theta7 W) (r ^ j • z) = T
  rw [twisted_translate, add_comm _ (boundedToRealPair c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * theta7 W
    (boundedToRealPair c + scaledLatticePoint r l) * h₂)

end Reduction24
