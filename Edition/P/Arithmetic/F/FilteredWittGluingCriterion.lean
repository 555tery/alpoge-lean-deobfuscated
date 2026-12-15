/- Reading edition
Defines a common nonvanishing function condition with filtered factorizations, proves
monotonicity in its bound and derives Witt gluing for polynomial quotient rings.
-/

module
public import P.Arithmetic.W.WittGluingLocalLogEstimate
public import P.Arithmetic.S.StageIndexTransfersPolynomialFacts
public import P.Arithmetic.W.WittFiltrationWeightsAndLogSums
import all P.Arithmetic.W.WittFiltrationWeightsAndLogSums

@[expose] public section

noncomputable section

open AuxiliaryTheory NumberField Module StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.HeightElimination (onePlusLogAbsDiscriminant)

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section Approximation3
variable {A φ : Type} [CommRing A]

def HasFilteredCommonMultiple (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittPoint p A, ∃ Φ : RealizationFunctionRing p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ weightedLevel p (Z f) (k * p), Φ = residueEvaluation p (β f) ^ p * r

theorem HasFilteredCommonMultiple.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : HasFilteredCommonMultiple k Z β) (hk : k ≤ k') :
    HasFilteredCommonMultiple k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, hPhi, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, hPhi, fun f => ?_⟩
  obtain ⟨r, hr, hPhiAux7⟩ := hΦ f
  exact ⟨r, weighted_level_mono le_rfl (Nat.mul_le_mul_right p hk) hr, hPhiAux7⟩

private def quotientWittRealization {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (hx : VanishesOnIdeal3 I x) : WittPoint p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem quotient_witt_realization_variable {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (hx : VanishesOnIdeal3 I x) (l : ι) :
    quotientWittRealization x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [quotientWittRealization]

theorem HasFilteredCommonMultiple.witt_gluing_of_variable_cover {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : HasFilteredCommonMultiple k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (hDataZ : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    WittGluingCondition I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, hPhi, hΦ⟩ := h p hp (quotientWittRealization x₀ hx₀)
  choose r hr hPhiAux7 using hΦ
  have hrep : ∀ f, IsWeightedPolyEval p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := weightedPolyEval_of_mem_filtration (hDataZ f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR hRStep using hrep
  have key : ∀ x (hx : VanishesOnIdeal3 I x) f, frobeniusScaledWittEval p z β R x f = Φ (quotientWittRealization x hx) := by
    intro x hx f
    rw [hPhiAux7 f]
    simp only [frobeniusScaledWittEval, Pi.mul_apply, Pi.pow_apply, liftToZeroCoordinates_apply, hRStep f,
        quotient_witt_realization_variable]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact hPhi

end Approximation3

end ArithmeticCore.FrobeniusProjectiveFiltration
