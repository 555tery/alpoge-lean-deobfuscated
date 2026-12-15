/- Reading edition
Expands derivations in a coordinate basis and derives determinant identities for changes
of derivations, dual coordinates, and logarithmic derivatives.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
open ArithmeticCore.Complete2

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem sum_smul_derivations_apply2 (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem derivation_eq_sum_basis2 {τ : Fin n → K} {shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hShiftDelta : ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • shiftDerivation j := by
  have key : ∀ a, shiftDerivation.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← shiftDerivation.sum_repr D]
    rw [sum_smul_derivations_apply2]
    simp [hShiftDelta]
  conv_lhs => rw [← shiftDerivation.sum_repr D]
  simp_rw [key]

theorem jacobian_change_of_derivations {τ : Fin n → K} {shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hShiftDelta : ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    jacobianDet4 d u = jacobianDet4 (fun j => shiftDerivation j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold jacobianDet4
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, derivation_eq_sum_basis2 hShiftDelta (d l), sum_smul_derivations_apply2]
  simp only [Matrix.of_apply, mul_comm]

theorem jacobian_mul_transition_det_eq_one {τ : Fin n → K} {shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hShiftDelta : ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    jacobianDet4 (fun j => shiftDerivation j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← jacobian_change_of_derivations hShiftDelta d y]
  unfold jacobianDet4
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem log_jacobian_eq_jacobian_div_prod (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = jacobianDet4 δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
