import RationalAbc.Elimination.IdealPowerDerivative
import RationalAbc.Elimination.ProductWeights
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Extracting an irreducible factor

Project 11, P.M30838. Original mathematics: Alpöge–Anonymous–Claude.
If every irreducible divisor had a low-weight nonvanishing derivative
modulo the prime ideal, unique factorization and the extremal product
weight inequalities would propagate this witness to the whole polynomial,
contradicting its derivative-vanishing bound. The proof uses the shared
standalone Witt-coordinate and derivative definitions.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 43–46
def IrreducibleFactorCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ)
    (q : Ideal (WittCoordinatePolynomial K (constantDepth r n)))
    (R : WittCoordinatePolynomial K (constantDepth r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ weightAtMost p (constantDepth r n) K 1 (p * θ) →
    DerivativesInIdeal p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, DerivativesInIdeal p q (indexWeight p 1 a / p) F

-- Project 11 · P.M00775 · line 86
def IrreducibleFactorFromExtremes : Prop := ProductWeightExtremes → IrreducibleFactorCriterion

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
-- Project 11 · P.M30838 · lines 11–13
private def expandModuloIdeal (q : Ideal (WittCoordinatePolynomial K (constantDepth r n))) :
    WittCoordinatePolynomial K (constantDepth r n) →+* MvPolynomial (WittCoordIdx (constantDepth r n)) (WittCoordinatePolynomial K (constantDepth r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (expandAtSum p (constantDepth r n) K).toRingHom

-- Project 11 · P.M30838 · lines 15–18
private theorem mem_support_expandModuloIdeal (q : Ideal (WittCoordinatePolynomial K (constantDepth r n))) (F : WittCoordinatePolynomial K (constantDepth r n)) (I : WittMultiIndex (constantDepth r n)) :
    I ∈ (expandModuloIdeal p K q F).support ↔ wittDerivative p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
-- Project 11 · P.M30838 · lines 21–22
private def HasSmallNonvanishingDerivative (q : Ideal (WittCoordinatePolynomial K (constantDepth r n))) (F : WittCoordinatePolynomial K (constantDepth r n)) : Prop :=
  ∃ I ∈ (expandModuloIdeal p K q F).support, ∃ a ∈ F.support, indexWeight p 1 I ≤ indexWeight p 1 a / p

-- Project 11 · P.M30838 · lines 24–64 · adapted
set_option backward.isDefEq.respectTransparency false in
theorem extract_irreducible_factor : IrreducibleFactorFromExtremes := by
  intro ext p _ K _ r n q R θ hq hR hWeight hind
  letI : q.IsPrime := hq
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : WittCoordIdx (constantDepth r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * coordWeight p v
  have hw : ∀ a : WittMultiIndex (constantDepth r n), indexWeight p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : WittCoordinatePolynomial K (constantDepth r n), x ≠ 0 → x ∣ R → HasSmallNonvanishingDerivative p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hUnitNotMem : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_support_expandModuloIdeal q _ 0).2 ?_, 0, ?_, by simp [indexWeight]⟩
      · have hcop : expandAtSum p (constantDepth r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (expandAtSum p (constantDepth r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hNonzero hDiv
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hDiv)
      obtain ⟨a₁, ha₁, hFailure⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hDiv)
      unfold DerivativesInIdeal at hFailure
      push Not at hFailure
      obtain ⟨I₁, hle₁, hI₁⟩ := hFailure
      rw [← mem_support_expandModuloIdeal] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hLargeWeight⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : indexWeight p 1 a ≤ p * θ := ((mem_weightAtMost_iff).1 hWeight) a ha
  have hθ : indexWeight p 1 I ≤ θ := by
    calc indexWeight p 1 I ≤ indexWeight p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_support_expandModuloIdeal q R I).1 hI (hind I hθ)

end RationalAbcReading.Elimination
