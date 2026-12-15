/- Reading edition
Uses character orthogonality and modular inversion on the imaginary axis to show that
weighted coefficient sums over a matrix subspace and its orthogonal complement are
negatives.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework
public import P.Consequences.D.DualMatrixFormVanishingPairings

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.hKPow
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem tracePairing_eq_det_add_sub (X Y : ModMatrix p) : traceAdjugatePairing X Y = (X + Y).det - X.det - Y.det := by
  simp only [traceAdjugatePairing, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem trace_adjugate_pairing_comm2 (X Y : ModMatrix p) : traceAdjugatePairing X Y = traceAdjugatePairing Y X := by
  rw [tracePairing_eq_det_add_sub, tracePairing_eq_det_add_sub, add_comm]; ring

theorem tracePairing_add_left2 (X X' Y : ModMatrix p) : traceAdjugatePairing (X + X') Y =
    traceAdjugatePairing X Y + traceAdjugatePairing X' Y := by
  simp [traceAdjugatePairing, add_mul]

theorem is_ortho_neg_iff (U : Sub p) (X : ModMatrix p) : OrthogonalToSubspace U (-X) ↔ OrthogonalToSubspace U X := by
  simp [OrthogonalToSubspace, traceAdjugatePairing]

theorem subspace_character_sum (U : Sub p) (Y : ModMatrix p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-traceAdjugatePairing X Y) else 0) =
      if OrthogonalToSubspace U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-traceAdjugatePairing X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [trace_adjugate_pairing_comm2, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [OrthogonalToSubspace, not_forall] at h
    obtain ⟨Z, hDataZ, hNonzero⟩ := h
    have h1 : ZMod.stdAddChar (-traceAdjugatePairing Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact hNonzero (by rw [trace_adjugate_pairing_comm2]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-traceAdjugatePairing X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right hDataZ, tracePairing_add_left2, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def point2 (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem imaginary_point_sq (t : ℝ) (ht : 0 < t) : (point2 t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [point2, mul_pow]

omit [Fact p.Prime] in
theorem q_param_imaginary_point_pow (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (point2 t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [point2, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem modular_s_smul_imaginary_point (t : ℝ) (ht : 0 < t) : ModularGroup.S • point2 t ht = point2 t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [point2, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def haMem2 (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def dualWeight (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem hasSum_neg_of_dualForm {G : ModMatrix p → ℍ → ℂ} {g : ℕ → ModMatrix p → ℂ} (hG : IsDualWeightTwoMatrixForm G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (haMem2 y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (dualWeight p i y m : ℂ) * ∑ X, if OrthogonalToSubspace U X then g m X else 0) (-s) := by
  obtain ⟨hExp, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : ModMatrix p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (point2 t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (hExp X).2 (point2 t ht)
      simp only [pow_zero, one_mul, q_param_imaginary_point_pow] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold haMem2
    congr 1
    field_simp, ?_⟩
  have h := (key (OrthogonalToSubspace U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold dualWeight
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (point2 _ (inv_pos.2 ht)) else 0) = (point2 _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-traceAdjugatePairing X Y) else 0) * G Y (point2 _ ht)) := fun X => by
      rw [← modular_s_smul_imaginary_point _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, subspace_character_sum, hU]
    simp only [imaginary_point_sq, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : ModMatrix p, if OrthogonalToSubspace U X then G X (point2 _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end LargeGaloisImages.hKPow
