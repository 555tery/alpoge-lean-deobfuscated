/- Reading edition
Shows Herbrand quotients multiply along an equivariant short exact sequence 0→A→B→C→0 with
σⁿ = 1, and that finiteness of two Tate cohomology pairs forces the third, via an exact
hexagon.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.C.CyclicCohomologySixTermSequence
import P.Analytic.E.ExactHexagonCardinalityIdentity

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

private lemma herbrandQuotient_mul_of_exact_hexagon {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (sigmaMap2 : AddMonoid.End B) (sigmaC : AddMonoid.End C) (n : ℕ)
    (hA : hasFiniteTateCohomology σA n) (hB : hasFiniteTateCohomology sigmaMap2 n) (hC : hasFiniteTateCohomology sigmaC n)
    (f₀ : FixedPointsModNorm σA n →+ FixedPointsModNorm sigmaMap2 n) (f₁ : FixedPointsModNorm sigmaMap2 n →+ FixedPointsModNorm sigmaC n) (f₂ : FixedPointsModNorm sigmaC n →+ oddTateCohomology σA n)
    (f₃ : oddTateCohomology σA n →+ oddTateCohomology sigmaMap2 n) (f₄ : oddTateCohomology sigmaMap2 n →+ oddTateCohomology sigmaC n) (f₅ : oddTateCohomology sigmaC n →+ FixedPointsModNorm σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    herbrandQuotient sigmaMap2 n = herbrandQuotient σA n * herbrandQuotient sigmaC n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := card_mul_eq_of_exact_hexagon f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (oddTateCohomology σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (oddTateCohomology sigmaMap2 n) := by exact_mod_cast Nat.card_pos
  have hCardRatPos : (0 : ℚ) < Nat.card (oddTateCohomology sigmaC n) := by exact_mod_cast Nat.card_pos
  have hCardProductEq : (Nat.card (FixedPointsModNorm σA n) : ℚ) * Nat.card (FixedPointsModNorm sigmaC n) * Nat.card (oddTateCohomology sigmaMap2 n) =
      (Nat.card (FixedPointsModNorm sigmaMap2 n) : ℚ) * Nat.card (oddTateCohomology σA n) * Nat.card (oddTateCohomology sigmaC n) := by
    exact_mod_cast key
  unfold herbrandQuotient
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 hCardRatPos).ne']
  linear_combination -hCardProductEq

theorem herbrandQuotient_mul_of_short_exact {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (sigmaMap2 : AddMonoid.End B) (sigmaC : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = sigmaMap2 (f a)) (hgSigma : ∀ b, g (sigmaMap2 b) = sigmaC (g b))
    (hA : σA ^ n = 1) (hB : sigmaMap2 ^ n = 1) (hC : sigmaC ^ n = 1) :
    (hasFiniteTateCohomology σA n → hasFiniteTateCohomology sigmaC n → hasFiniteTateCohomology sigmaMap2 n ∧ herbrandQuotient sigmaMap2 n = herbrandQuotient σA n * herbrandQuotient sigmaC n) ∧
    (hasFiniteTateCohomology σA n → hasFiniteTateCohomology sigmaMap2 n → hasFiniteTateCohomology sigmaC n ∧ herbrandQuotient sigmaMap2 n = herbrandQuotient σA n * herbrandQuotient sigmaC n) ∧
    (hasFiniteTateCohomology sigmaMap2 n → hasFiniteTateCohomology sigmaC n → hasFiniteTateCohomology σA n ∧ herbrandQuotient sigmaMap2 n = herbrandQuotient σA n * herbrandQuotient sigmaC n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    exists_cyclic_six_term_exact σA sigmaMap2 sigmaC n f g hf hg hfg hfσ hgSigma hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : hasFiniteTateCohomology sigmaMap2 n := ⟨finite_of_exact_finite_ends f₀ f₁ e₀, finite_of_exact_finite_ends f₃ f₄ e₃⟩
    exact ⟨hb, herbrandQuotient_mul_of_exact_hexagon σA sigmaMap2 sigmaC n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : hasFiniteTateCohomology sigmaC n := ⟨finite_of_exact_finite_ends f₁ f₂ e₁, finite_of_exact_finite_ends f₄ f₅ e₄⟩
    exact ⟨hc, herbrandQuotient_mul_of_exact_hexagon σA sigmaMap2 sigmaC n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : hasFiniteTateCohomology σA n := ⟨finite_of_exact_finite_ends f₅ f₀ e₅, finite_of_exact_finite_ends f₂ f₃ e₂⟩
    exact ⟨ha, herbrandQuotient_mul_of_exact_hexagon σA sigmaMap2 sigmaC n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end CyclicCohomology

end RayNormReciprocity

end Deduction2
