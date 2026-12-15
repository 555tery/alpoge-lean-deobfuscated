/- Reading edition
Uses a common denominator and complementary powers to represent evaluated stage factor
inverses by polynomial evaluations of degree at most (g + 2)²⁰.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements
import P.Vojta.I.IntegerPolynomialBoundProperties

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace StageFactorBoundsTransfer

variable {s r : ℕ} {φ : Type} (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r)

private theorem bounded_mono159 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded2 a p) : Bounded2 b p :=
  (polynomial_bound_properties2 σ σ a b p 0).1 h hp

private theorem bounded_X {σ : Type} (v : σ) : Bounded2 1 (X v : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 v

private theorem bounded_one {σ : Type} : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  have h := (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem bounded_zero {σ : Type} : Bounded2 1 (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.1

private theorem bounded_wiring_matrix_entry (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j l k) := by
  unfold Wiring.eventual_base_mem
  split_ifs
  · exact bounded_X _
  · exact bounded_one
  · exact bounded_zero

private theorem bounded_stage_matrix_det (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (stageMinorDet (γ := 𝓛.γ) P j) := by
  have h := (polynomial_bound_properties2 (𝓛.γ ⊕ SectionInputIndex s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => bounded_wiring_matrix_entry P 𝓛 j _ _)
  simpa [stageMinorDet, Fintype.card_fin] using h

private theorem bounded_renamed_jacobian_det {g : ℕ} (hFamily15 : 𝓛.Size2 g) :
    Bounded2 (r * (2 * g + r)) (jacobianDetPoly (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded2 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (polynomial_bound_properties2 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (hFamily15.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded2 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (polynomial_bound_properties2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have hDetAux4 := (polynomial_bound_properties2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at hDetAux4
  exact (polynomial_bound_properties2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ SectionInputIndex s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 hDetAux4 _

private theorem bounded_stage_factor [Fintype φ] {D W T θ e t g : ℕ} (hStageData4 : StageParameterHypotheses D W T θ e t g P 𝓛)
    (i : FactorIndex s r φ) : Bounded2 ((g + 2) ^ 4) (stageFactorPoly P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := hStageData4.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact bounded_mono159 h1 (bounded_X _)
  · exact bounded_mono159 h1 (bounded_X _)
  · exact bounded_mono159 h1 (bounded_X _)
  · refine bounded_mono159 ?_ (bounded_stage_matrix_det P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded2 _ (triangular j f (k, k))
    simp only [triangular, le_refl, ↓reduceIte]
    exact bounded_mono159 h1 (bounded_X _)
  · refine bounded_mono159 ?_ (bounded_renamed_jacobian_det 𝓛 hStageData4.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R)

private theorem eval_stage_denominator (g : ℕ) :
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) = ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g := by
  simp [exists_shift_large_norm_denominator, map_prod, map_pow]

private theorem eval_cleared_numerator (g : ℕ) (k : FactorIndex s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    evaluationHom2 c x (scaledPoly P 𝓛 g k a) =
      evaluationHom2 c x a * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ (weight13 g - k i) := by
  simp [scaledPoly, map_mul, map_prod, map_pow]

private theorem exists_bounded_degree_eval_factorization (hFE : ComplementaryPowerCancellation) {g : ℕ}
    (hScaledBounded : ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a))
    (E : R) (hE : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded2 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      evaluationHom2 c x a = E * evaluationHom2 c x A := by
  have hRenamed : E * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g = 1 := by
    rw [← eval_stage_denominator, mul_comm]; exact hE
  have h := hFE R (FactorIndex s r φ) (fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)) (weight13 g) 0 E
    (evaluationHom2 c x a) (fun _ => Nat.zero_le _) hRenamed
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨scaledPoly P 𝓛 g 0 a, (hScaledBounded 0 a ha).1, ?_⟩
  rw [eval_cleared_numerator]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem exists_bounded_stage_factor_inverse [DecidableEq φ] (hFE : ComplementaryPowerCancellation) {g : ℕ}
    (hScaledBounded : ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a))
    (E : R) (hE : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1) (i : FactorIndex s r φ) :
    ∃ a', evaluationHom2 c x (stageFactorPoly P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * evaluationHom2 c x A := by
  have hRenamed : E * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g = 1 := by
    rw [← eval_stage_denominator, mul_comm]; exact hE
  have hk : ∀ i', of_single i 1 i' ≤ weight13 g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold of_single weight13
    split_ifs <;> omega
  have h := hFE R (FactorIndex s r φ) (fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)) (weight13 g)
    (of_single i 1) E 1 hk hRenamed
  have hProdBound : ∏ i', evaluationHom2 c x (stageFactorPoly P 𝓛 i') ^ of_single i 1 i' = evaluationHom2 c x (stageFactorPoly P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [of_single]
    · intro b _ hb; simp [of_single, hb]
    · simp
  rw [hProdBound] at h
  refine ⟨E * evaluationHom2 c x (scaledPoly P 𝓛 g (of_single i 1) 1), ?_,
    scaledPoly P 𝓛 g (of_single i 1) 1, (hScaledBounded _ 1 (bounded_mono159 (Nat.one_le_pow _ _ (by omega)) bounded_one)).1, rfl⟩
  rw [eval_cleared_numerator, map_one]
  linear_combination h

end StageFactorBoundsTransfer

open StageFactorBoundsTransfer in
theorem stage_factor_bounds_transfer : StageFactorBoundsTransfer := by
  intro hFE hFApplied hIndexJ s r D W T θ e t g φ _ _ P 𝓛 hStageData4 hScaledBounded R _ c x E hE q q' z
  have key : ∀ i, q' (evaluationHom2 c x (stageFactorPoly P 𝓛 i)) := fun i =>
    ⟨exists_bounded_degree_eval_factorization P 𝓛 c x hFE hScaledBounded E hE _ (bounded_stage_factor P 𝓛 hStageData4 i),
      exists_bounded_stage_factor_inverse P 𝓛 c x hFE hScaledBounded E hE i⟩
  have hBase4 : q' 1 := by
    have h1 : Bounded2 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      bounded_mono159 (Nat.one_le_pow _ _ (by omega)) bounded_one
    obtain ⟨A, hA, hA'⟩ := exists_bounded_degree_eval_factorization P 𝓛 c x hFE hScaledBounded E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (evaluationHom2 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact hBase4
    · exact key (.inr (.inr (.inl ())))
  · rw [← (hFApplied s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => evaluationHom2 c x (coord2 l)) _)
    rw [hIndexJ s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end ArithmeticCore.FixedDegree2
