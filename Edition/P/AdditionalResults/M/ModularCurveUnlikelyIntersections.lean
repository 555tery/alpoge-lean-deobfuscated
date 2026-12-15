/- Reading edition
Defines the normalized modular function E4³/Δ, CM values, modular relations of level N,
and statements on curves meeting special points, with basic examples such as the value at
i.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections

open UpperHalfPlane ModularForm

noncomputable section

abbrev AlgNumbers : Type := algebraicClosure ℚ ℂ

def jScaled (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def IsModularRelated (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = jScaled τ ∧ y = jScaled τ'

def IsCM2 (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = jScaled τ

def IsSpecialCoordinatePair {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCM2 (x i) else ∃ N : ℕ, IsModularRelated N (x i) (x k)

def zeroLocus2 {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def complexZeroLocus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def IsNonSpecialIdeal {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), IsCM2 c → ∃ x ∈ zeroLocus2 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ zeroLocus2 p, ¬ IsModularRelated N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def ZilberPinkHolds2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → IsNonSpecialIdeal p →
        {x | x ∈ complexZeroLocus p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ IsSpecialCoordinatePair x i k ∧ IsSpecialCoordinatePair x i' k'}.Finite

def InfiniteCMImpliesModularRelation : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ complexZeroLocus p ∧ ∀ i : Fin n, IsCM2 (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ complexZeroLocus p, ∃ y ∈ complexZeroLocus p, x i ≠ y i) → (∃ x ∈ complexZeroLocus p,
              ∃ y ∈ complexZeroLocus p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ complexZeroLocus p, IsModularRelated N (x i) (x k)

theorem jScaled_mul_discriminant (τ : ℍ) : jScaled τ * discriminant τ = E₄ τ ^ 3 := by
  unfold jScaled
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem isCM_jScaled_I : IsCM2 (jScaled UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem isModularRelated_one_self (τ : ℍ) : IsModularRelated 1 (jScaled τ) (jScaled τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem not_isModularRelated_zero (x y : ℂ) : ¬ IsModularRelated 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem bot_isPrime_dim_one_nonSpecial (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        IsNonSpecialIdeal (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ zeroLocus2 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end ModularUnlikelyIntersections
