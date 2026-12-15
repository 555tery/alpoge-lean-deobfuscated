/- Reading edition
Uses a bilinear bracket to extract an invariant line from a singular covariant frame, then
reduces nonsingularity to transport entry vanishing and Riccati nonexistence.
-/

import Mathlib
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.CovariantFrameCriterion

open Matrix

noncomputable section

def NoRiccatiSolution : Prop :=
  ∀ (ackermannBound2 K : Type) [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K]
    (s : K) (hInvol : Derivation ackermannBound2 K K) (l : K), AdmissibleSetup s hInvol l →
    ∀ r : K, 2 * l * (l - 1) * hInvol r + hInvol l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {ackermannBound2 K : Type*} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

def monoElt (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def det_bounded (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem derivation_two_eq_zero2 (hInvol : Derivation ackermannBound2 K K) : hInvol (2 : K) = 0 := by
  simpa using hInvol.map_natCast 2

theorem delta_components (hInvol : Derivation ackermannBound2 K K) (l : K) (n : Fin 3 → K) :
    delta5 hInvol l n 0 = hInvol (n 0) - hInvol l * (2 * CyclicIsogenyBounds.a l * n 1) ∧
    delta5 hInvol l n 1 = hInvol (n 1) - hInvol l * (-(1 / 2) * n 0 + CyclicIsogenyBounds.a l * n 2) ∧
    delta5 hInvol l n 2 = hInvol (n 2) - hInvol l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [delta5, legendreConnectionMatrix, connectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem delta_bracket (hInvol : Derivation ackermannBound2 K K) (l : K) (n m : Fin 3 → K) :
    delta5 hInvol l (monoElt n m) = monoElt (delta5 hInvol l n) m + monoElt n (delta5 hInvol l m) := by
  obtain ⟨a0, a1, a2⟩ := delta_components hInvol l (monoElt n m)
  obtain ⟨n0, n1, hDeltaN⟩ := delta_components hInvol l n
  obtain ⟨m0, m1, hDeltaM⟩ := delta_components hInvol l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [monoElt, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, derivation_two_eq_zero2]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [monoElt, Pi.add_apply, n0, n1, hDeltaN, m0, m1, hDeltaM]
    simp [Derivation.leibniz, derivation_two_eq_zero2]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [monoElt, Pi.add_apply, n1, hDeltaN, m1, hDeltaM]
    simp [Derivation.leibniz, derivation_two_eq_zero2]; ring

theorem cross_self2 (n : Fin 3 → K) : monoElt n n = 0 := by
  funext i; fin_cases i <;> simp [monoElt, mul_comm]

theorem cross_cross_eq_triple_smul (n m p : Fin 3 → K) : monoElt (monoElt n m) (monoElt n p) = (-4 * det_bounded n m p) • n := by
  funext i; fin_cases i <;> simp [monoElt, det_bounded] <;> ring

theorem exists_smul_of_bracket_eq_zero [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : monoElt n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [monoElt] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem covariant_frame_det_eq_triple_product (hInvol : Derivation ackermannBound2 K K) (l : K) (n : Fin 3 → K) :
    (covariantDerivativeMatrix hInvol l n).det = det_bounded n (delta5 hInvol l n) (delta5 hInvol l (delta5 hInvol l n)) := by
  simp [covariantDerivativeMatrix, Matrix.det_fin_three, det_bounded]; ring

theorem exists_invariant_line_of_det_eq_zero [CharZero K] (hInvol : Derivation ackermannBound2 K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : det_bounded n (delta5 hInvol l n) (delta5 hInvol l (delta5 hInvol l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, delta5 hInvol l v = β • v := by
  by_cases hc : monoElt n (delta5 hInvol l n) = 0
  · obtain ⟨β, hβ⟩ := exists_smul_of_bracket_eq_zero hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply exists_smul_of_bracket_eq_zero hc
    rw [delta_bracket, cross_self2, zero_add, cross_cross_eq_triple_smul, hd]; simp

end Field

section Main

variable {ackermannBound2 K : Type*} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K] [CharZero K]

theorem derivation_triple_product (hInvol : Derivation ackermannBound2 K K) (x y z : K) :
    hInvol (x * y * z) = hInvol x * y * z + x * hInvol y * z + x * y * hInvol z := by
  simp [Derivation.leibniz]; ring

theorem derivation_inv_two_eq_zero (hInvol : Derivation ackermannBound2 K K) : hInvol ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, derivation_two_eq_zero2]; simp

theorem invariant_line_derivatives (hInvol : Derivation ackermannBound2 K K) (l β : K) (v : Fin 3 → K)
    (hWitness : delta5 hInvol l v = β • v) :
    hInvol (v 0) = β * v 0 + hInvol l * (2 * CyclicIsogenyBounds.a l * v 1) ∧
    hInvol (v 1) = β * v 1 + hInvol l * (-(2⁻¹) * v 0 + CyclicIsogenyBounds.a l * v 2) ∧
    hInvol (v 2) = β * v 2 - hInvol l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := delta_components hInvol l v
  have h0 := congrFun hWitness 0
  have h1 := congrFun hWitness 1
  have h2 := congrFun hWitness 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem a_ne_zero2 {l : K} (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) : CyclicIsogenyBounds.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr hNeZero33
  simp [CyclicIsogenyBounds.a, hNe19, this]

theorem two_mul_lambda_mul_sub_one_mul_a {l : K} (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) : 2 * l * (l - 1) * CyclicIsogenyBounds.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr hNeZero33
  simp only [CyclicIsogenyBounds.a]; field_simp

theorem invariant_line_first_coord_ne_zero (hInvol : Derivation ackermannBound2 K K) (l β : K) (v : Fin 3 → K) (hdl : hInvol l ≠ 0)
    (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) (hVNeZero3 : v ≠ 0) (hWitness : delta5 hInvol l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := invariant_line_derivatives hInvol l β v hWitness
  have ha := a_ne_zero2 hNe19 hNeZero33
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply hVNeZero3; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem derivation_invariant_line_quadratic (hInvol : Derivation ackermannBound2 K K) (l β : K) (v : Fin 3 → K) (hWitness : delta5 hInvol l v = β • v) :
    hInvol (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := invariant_line_derivatives hInvol l β v hWitness
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem no_nonisotropic_invariant_line (hM2 : ConjugationEstimates) (ackermannBound2 K : Type) [Field ackermannBound2] [CharZero ackermannBound2] [Field K]
    [Algebra ackermannBound2 K] (s : K) (hInvol : Derivation ackermannBound2 K K) (l : K) (hS : AdmissibleSetup s hInvol l) (β : K)
    (v : Fin 3 → K) (hVNeZero3 : v ≠ 0) (hWitness : delta5 hInvol l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound2 K).injective
  obtain ⟨hTrdeg2, hfin, hdl, hNe19, hNeZero33⟩ := hS
  have he := invariant_line_first_coord_ne_zero hInvol l β v hdl hNe19 hNeZero33 hVNeZero3 hWitness
  obtain ⟨h0, h1, h2⟩ := invariant_line_derivatives hInvol l β v hWitness
  set detInv := (v 1 * v 1 - v 0 * v 2)⁻¹ with hq5
  have hDerivativeEq2 : hInvol detInv = -2 * β * detInv := by
    rw [hq5, Derivation.leibniz_inv, derivation_invariant_line_quadratic hInvol l β v hWitness, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * detInv
  have hΨ : Ψ.map hInvol = hInvol l • (legendreConnectionMatrix l * Ψ) - hInvol l • (Ψ * legendreConnectionMatrix l) := by
    have hPsiEq : ∀ i j, Ψ i j = v i * w j * detInv := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have hW2Eq : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, hPsiEq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, hPsiEq,
      smul_eq_mul, derivation_triple_product]
    fin_cases i <;> fin_cases j <;>
      simp [legendreConnectionMatrix, connectionMatrix, hw0, hw1, hW2Eq, Derivation.leibniz, derivation_inv_two_eq_zero, h0, h1, h2, hDerivativeEq2] <;> ring
  have := hM2 ackermannBound2 K s hInvol l l ⟨hTrdeg2, hfin, hdl, hNe19, hNeZero33⟩ hNe19 hNeZero33 Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * detInv := rfl
  rw [e] at this
  have hDetInvNe : detInv ≠ 0 := inv_ne_zero hq
  simp [he, hDetInvNe] at this

theorem riccati_of_isotropic_invariant_line (hInvol : Derivation ackermannBound2 K K) (l β : K) (v : Fin 3 → K)
    (hdl : hInvol l ≠ 0) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) (hVNeZero3 : v ≠ 0) (hWitness : delta5 hInvol l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * hInvol (v 1 / v 0) + hInvol l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := invariant_line_first_coord_ne_zero hInvol l β v hdl hNe19 hNeZero33 hVNeZero3 hWitness
  obtain ⟨h0, h1, _⟩ := invariant_line_derivatives hInvol l β v hWitness
  have hLamResult := two_mul_lambda_mul_sub_one_mul_a (K := K) hNe19 hNeZero33
  set r := v 1 / v 0 with hr0
  have hRMul : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : hInvol r * v 0 ^ 2 = v 0 * hInvol (v 1) - v 1 * hInvol (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * hInvol r + hInvol l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + hInvol l * (r * v 0 + v 1) * hRMul
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - hInvol l * hq
      + hInvol l * (v 0 * v 2 - 2 * v 1 ^ 2) * hLamResult
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem frame_det_ne_zero_of_no_riccati (hM2 : ConjugationEstimates) (hR : NoRiccatiSolution) : hCubeMul := by
  intro ackermannBound2 K _ _ _ _ s hInvol l hS n hn hDeriv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound2 K).injective
  rw [covariant_frame_det_eq_triple_product] at hDeriv
  obtain ⟨v, hVNeZero3, β, hWitness⟩ := exists_invariant_line_of_det_eq_zero hInvol l n hn hDeriv
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨hTrdeg2, hfin, hdl, hNe19, hNeZero33⟩ := hS
    exact hR ackermannBound2 K s hInvol l ⟨hTrdeg2, hfin, hdl, hNe19, hNeZero33⟩ (v 1 / v 0)
      (riccati_of_isotropic_invariant_line hInvol l β v hdl hNe19 hNeZero33 hVNeZero3 hWitness hq)
  · exact no_nonisotropic_invariant_line hM2 ackermannBound2 K s hInvol l hS β v hVNeZero3 hWitness hq

end Main

end

end CyclicIsogenyBounds.M.CovariantFrameCriterion
