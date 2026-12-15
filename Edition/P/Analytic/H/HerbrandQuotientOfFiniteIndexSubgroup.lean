/- Reading edition
Shows a stable finite-index subgroup has the same Herbrand quotient as the ambient group
and is cohomologically finite exactly when the ambient group is.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.H.HerbrandQuotientShortExactSequence
import P.Analytic.H.HerbrandQuotientOfFiniteModule
import P.Analytic.C.CyclicCohomologySixTermSequence
import P.Analytic.E.ExactHexagonCardinalityIdentity

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

private lemma natCard_eq_zero_iff_not_finite (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem herbrandQuotient_finiteIndex_eq (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (sigmaRestrict : AddMonoid.End H) (hSigmaRestrict : ∀ h : H, (sigmaRestrict h : A) = σ h) :
    (hasFiniteTateCohomology sigmaRestrict n ↔ hasFiniteTateCohomology σ n) ∧ herbrandQuotient sigmaRestrict n = herbrandQuotient σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (sigmaRestrict ⟨x, hx⟩).2
    rw [hSigmaRestrict] at this
    exact this
  let sigmaQuot : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have hMkComm : ∀ a : A, sigmaQuot (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have hSemiconjMk : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ sigmaQuot :=
    fun a => (hMkComm a).symm
  have hSemiconjVal : Function.Semiconj (Subtype.val : H → A) sigmaRestrict σ := fun h => hSigmaRestrict h
  have hQ : sigmaQuot ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(sigmaQuot ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (hSemiconjMk.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have hPowEqOne : sigmaRestrict ^ n = 1 := by
    ext h
    show ((⇑(sigmaRestrict ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (hSemiconjVal.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have hQuotExact : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (sigmaRestrict a) = σ (H.subtype a) := fun a => hSigmaRestrict a
  have hMkSigma : ∀ b : A, QuotientAddGroup.mk' H (σ b) = sigmaQuot (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨hQPair, hQq⟩ := herbrandQuotient_finite_eq_one sigmaQuot n hQ
  obtain ⟨hQLeft, hQRight⟩ := hQPair
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    exists_cyclic_six_term_exact sigmaRestrict σ sigmaQuot n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hQuotExact hfσ hMkSigma hPowEqOne hσ hQ
  have ex := herbrandQuotient_mul_of_short_exact sigmaRestrict σ sigmaQuot n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hQuotExact hfσ hMkSigma
    hPowEqOne hσ hQ
  have i0 : Finite (FixedPointsModNorm sigmaRestrict n) ↔ Finite (FixedPointsModNorm σ n) := by
    constructor
    · intro h
      exact finite_of_exact_finite_ends f₀ f₁ e₀
    · intro h
      exact finite_of_exact_finite_ends f₅ f₀ e₅
  have hFiniteIff : Finite (oddTateCohomology sigmaRestrict n) ↔ Finite (oddTateCohomology σ n) := by
    constructor
    · intro h
      exact finite_of_exact_finite_ends f₃ f₄ e₃
    · intro h
      exact finite_of_exact_finite_ends f₂ f₃ e₂
  have iff : hasFiniteTateCohomology sigmaRestrict n ↔ hasFiniteTateCohomology σ n := by
    unfold hasFiniteTateCohomology
    rw [i0, hFiniteIff]
  refine ⟨iff, ?_⟩
  by_cases hfin : hasFiniteTateCohomology sigmaRestrict n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨hQLeft, hQRight⟩
    rw [heq, hQq, mul_one]
  · have hNotCond : ¬ hasFiniteTateCohomology σ n := fun h => hfin (iff.mpr h)
    unfold hasFiniteTateCohomology at hfin hNotCond
    unfold herbrandQuotient
    by_cases h0 : Finite (FixedPointsModNorm sigmaRestrict n)
    · have h1 : ¬ Finite (oddTateCohomology sigmaRestrict n) := fun h => hfin ⟨h0, h⟩
      have hNotFinite : ¬ Finite (oddTateCohomology σ n) := fun h => h1 (hFiniteIff.mpr h)
      rw [(natCard_eq_zero_iff_not_finite _).mpr h1, (natCard_eq_zero_iff_not_finite _).mpr hNotFinite]
      simp
    · have hNotFinite2 : ¬ Finite (FixedPointsModNorm σ n) := fun h => h0 (i0.mpr h)
      rw [(natCard_eq_zero_iff_not_finite _).mpr h0, (natCard_eq_zero_iff_not_finite _).mpr hNotFinite2]
      simp

end CyclicCohomology

end RayNormReciprocity

end Deduction2
