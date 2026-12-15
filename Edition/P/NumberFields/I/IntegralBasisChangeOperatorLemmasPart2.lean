/- Reading edition
Shows matrix operators on prime-indexed subobjects respect identity, inverses and order,
giving order isomorphisms for invertible matrices, and studies their compatibility with
Frobenius lifts and stable points.
-/

import P.NumberFields.I.IntegralBasisChangeLocalOperationsPart2
import P.NumberFields.O.OperatorMonotonicityAndPowersPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F}
namespace IntegralBasisChange2

private theorem op_one2 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.toSubmoduleModel.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.op_intMatrix ℓ (1 : Matrix ι ι ℤ) X
  rw [SubmoduleModel.Sub.map_one2] at h
  simpa [intMatrixCast] using h

private theorem op_left_inverse (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (hDistinct : t' * t = 1) (X : (B.pl ℓ).T.toSubmoduleModel.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, hDistinct, op_one2]

private theorem op_mono (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toSubmoduleModel.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def opOrderIso (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (hDistinct : t' * t = 1) : (B.pl ℓ).T.toSubmoduleModel.Sub ι ≃o (B.pl ℓ).T.toSubmoduleModel.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := op_left_inverse ℓ hDistinct
  right_inv := op_left_inverse ℓ (mul_eq_one_comm.1 hDistinct)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, op_mono ℓ t⟩
    simpa only [Equiv.coe_fn_mk, op_left_inverse ℓ hDistinct] using op_mono ℓ t' h

private theorem frobeniusLift_map_univariateOver (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (hDistinct : t' * t = 1) (S : B.M.Sub ι) : B.placeImage ℓ (S.map (toFieldMatrix t)) = B.op ℓ t (B.placeImage ℓ S) := by
  refine le_antisymm ?_ (B.op_sub ℓ t S)
  have hS : (S.map (toFieldMatrix t)).map (toFieldMatrix t') = S := by
    rw [SubmoduleModel.Sub.map_map2, toFieldMatrix, toFieldMatrix, ← Matrix.map_mul, hDistinct, Matrix.map_one _ (map_zero _) (map_one _),
      SubmoduleModel.Sub.map_one2]
  calc B.placeImage ℓ (S.map (toFieldMatrix t))
      = B.op ℓ t (B.op ℓ t' (B.placeImage ℓ (S.map (toFieldMatrix t)))) :=
        (op_left_inverse ℓ (mul_eq_one_comm.1 hDistinct) _).symm
    _ ≤ B.op ℓ t (B.placeImage ℓ ((S.map (toFieldMatrix t)).map (toFieldMatrix t'))) := op_mono ℓ t (B.op_sub ℓ t' _)
    _ = B.op ℓ t (B.placeImage ℓ S) := by rw [hS]

private theorem op_invariance_of_inverse (h : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (hDistinct : t' * t = 1) (X Y : (B.pl ℓ).T.toSubmoduleModel.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.op_rel_le ℓ t X Y) ?_
  have := h.op_rel_le ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [op_left_inverse ℓ hDistinct, op_left_inverse ℓ hDistinct] at this

private theorem op_point_pow_eq (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (hDistinct : t' * t = 1) (n : B.X ℓ) (hn : B.IsStableUnderIntegers ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.op_stable_pow_le ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (op_left_inverse ℓ (mul_eq_one_comm.1 hDistinct) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := op_mono ℓ t (B.op_stable_pow_le ℓ t' n hn)

theorem integral_basis_change_invariance (h : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (hDistinct : t' * t = 1) (hn : B.IsStableUnderIntegers ℓ n) :
    B.localHeight ℓ (S.map (toFieldMatrix t) : B.M.Sub ι) n = B.localHeight ℓ S n := by
  have hX := (B.pure2 ℓ S).1.1
  unfold ArithmeticModel2.localHeight Closed2.heightAt
  rw [frobeniusLift_map_univariateOver ℓ hDistinct]
  congr 1
  funext φ
  unfold Closed2.stepIndex
  rw [← h.op_scaled_rel_le ℓ t (-φ) hX]
  conv_lhs => rw [← op_point_pow_eq ℓ hDistinct n hn]
  have hinf := (opOrderIso ℓ hDistinct).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.scale2 (-φ) (B.placeImage ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, op_invariance_of_inverse h ℓ hDistinct, op_invariance_of_inverse h ℓ hDistinct]

end IntegralBasisChange2

end ArithmeticCore.NumberFields
