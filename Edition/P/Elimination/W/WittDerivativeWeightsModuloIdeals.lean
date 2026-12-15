/- Reading edition
Encodes Witt derivatives modulo an ideal as coefficients of the reduced addition pullback
and applies product weight estimates to study surviving low-weight derivatives.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def wittAdditionModIdeal (q : Ideal (CoordPolynomial K (constantDepth r n))) :
    CoordPolynomial K (constantDepth r n) →+* MvPolynomial (CoordIndex (constantDepth r n)) (CoordPolynomial K (constantDepth r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (wittAdditionPullback p (constantDepth r n) K).toRingHom

private theorem mem_addition_support_iff_deriv_not_mem (q : Ideal (CoordPolynomial K (constantDepth r n))) (F :
    CoordPolynomial K (constantDepth r n)) (I : WittMultiIndex (constantDepth r n)) :
    I ∈ (wittAdditionModIdeal p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def HasLowWeightDerivativeModIdeal (q : Ideal (CoordPolynomial K (constantDepth r n))) (F :
    CoordPolynomial K (constantDepth r n)) : Prop :=
  ∃ I ∈ (wittAdditionModIdeal p K q F).support, ∃ a ∈ F.support, indexWeight p 1 I ≤ indexWeight p 1 a / p

theorem extractIrreducibleFactor : FactorBoundOfProductExtrema := by
  intro ext p _ K _ r n q R θ hq hR hTheta hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : CoordIndex (constantDepth r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * coordWeight p v
  have hw : ∀ a : WittMultiIndex (constantDepth r n), indexWeight p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : CoordPolynomial K (constantDepth r n), x ≠ 0 → x ∣ R → HasLowWeightDerivativeModIdeal p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hCNotMem : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_addition_support_iff_deriv_not_mem q _ 0).2 ?_, 0, ?_, by simp [indexWeight]⟩
      · have hcop : wittAdditionPullback p (constantDepth r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (wittAdditionPullback p (constantDepth r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hFactor hProductDvd
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hProductDvd)
      obtain ⟨a₁, ha₁, hleOne⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hProductDvd)
      unfold DerivativesInIdeal at hleOne
      push Not at hleOne
      obtain ⟨I₁, hle₁, hI₁⟩ := hleOne
      rw [← mem_addition_support_iff_deriv_not_mem] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hCommonBound⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : indexWeight p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hTheta) ha
  have hθ : indexWeight p 1 I ≤ θ := by
    calc indexWeight p 1 I ≤ indexWeight p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_addition_support_iff_deriv_not_mem q R I).1 hI (hind I hθ)

end ArithmeticCore.PolynomialElimination
