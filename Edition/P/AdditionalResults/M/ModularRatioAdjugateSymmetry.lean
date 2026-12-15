/- Reading edition
Combines adjugate identities for triangular coefficients, exponent sums, finite products
and logarithmic tails to establish symmetry of the modular ratio under exchanging its
arguments.
-/

module

public import P.AdditionalResults.F.FourierCoefficientNegationSymmetry
public import P.AdditionalResults.D.DiscriminantProductsAndLevelWeights

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail
    exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

private theorem triangularCoeff_adjugate (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : triangularCoeff c ψ.adjugateMap a b d = triangularCoeff c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (upperTriangular d (-b) a)
  have hX : (upperTriangular d (-b) a : ModMatrix p).adjugate = upperTriangular a b d := by
    simp [upperTriangular, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [triangularCoeff]
  rw [h, mul_comm a d]

private theorem triangularCoeff_adjugate_neg (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.IsAdmissible13 t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    triangularCoeff c ψ.adjugateMap a b (-d) = triangularCoeff c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-upperTriangular d b (-a))
  have hX : (-upperTriangular d b (-a) : ModMatrix p).adjugate = upperTriangular a b (-d) := by
    simp [upperTriangular, Matrix.adjugate_fin_two_of]
  rw [hX, H.coeff_neg_matrix hF hψ] at h
  simp only [triangularCoeff]
  rw [h]
  congr 1
  ring

private theorem sub_char_zpow_swap {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem exponentSum_zero_adjugate (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) :
    exponentSum2 0 c ψ.adjugateMap m₀ = exponentSum2 1 c ψ m₀ := by
  simp only [exponentSum2, triangularCoeff_adjugate H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem exponentSum_one_adjugate2 (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) :
    exponentSum2 1 c ψ.adjugateMap m₀ = exponentSum2 0 c ψ m₀ := by
  simp only [exponentSum2, triangularCoeff_adjugate H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem finiteProduct_adjugate_swap (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    (τ₁ τ₂ : ℍ) : finiteProduct c ψ.adjugateMap m₀ τ₂ τ₁ = finiteProduct c ψ m₀ τ₁ τ₂ := by
  simp only [finiteProduct, triangularCoeff_adjugate H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact sub_char_zpow_swap ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def tripleSwapEquiv (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem logTail_adjugate_swap (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.IsAdmissible13 t) (τ₁ τ₂ : ℍ) : logTail c ψ.adjugateMap τ₂ τ₁ = logTail c ψ τ₁ τ₂ := by
  unfold logTail
  conv_rhs => rw [← (tripleSwapEquiv p).tsum_eq]
  congr 1
  funext x
  rw [triangularCoeff_adjugate_neg hF H hψ]
  simp only [tripleSwapEquiv, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem normalizedProduct_adjugate_swap (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.IsAdmissible13 t) (τ₁ τ₂ : ℍ) : normalizedProduct c ψ.adjugateMap m₀ τ₂ τ₁ = normalizedProduct c ψ m₀ τ₁ τ₂ := by
  simp only [normalizedProduct]
  rw [exponentSum_zero_adjugate H hψ, exponentSum_one_adjugate2 H hψ,
    finiteProduct_adjugate_swap H hψ, logTail_adjugate_swap hF H hψ,
    mul_comm (qParam p τ₂ ^ (-exponentSum2 1 c ψ m₀))]

private theorem jExponent_adjugate (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) :
    jExponent c ψ.adjugateMap m₀ = jExponent c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [jExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem IsAdmissibleData.modularRatio_adjugate_swap (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.IsAdmissible13 t)
    (τ₁ τ₂ : ℍ) : modularRatio c ψ m₀ N₀ τ₁ τ₂ = modularRatio c ψ.adjugateMap m₀ N₀ τ₂ τ₁ := by
  have he : Even (jExponent c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [jExponent]; ring⟩
  simp only [modularRatio, scaledDiscriminantProduct, H.constantLift_adjugate_swap hψ, ext_adjugate_swap]
  rw [normalizedProduct_adjugate_swap hF H hψ,
    jExponent_adjugate H hψ, ← neg_sub (modularJ τ₁) (modularJ τ₂), he.neg_zpow]
  ring

end LargeGaloisImages.E
