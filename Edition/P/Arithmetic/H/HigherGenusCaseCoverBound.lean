/- Reading edition
Bounds rational zeros of a primitive polynomial whose curve has genus at least two by a
uniform constant, then uses this to establish the higher genus case of the cover argument.
-/

module
public import P.Arithmetic.I.IntegralPointCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis

namespace HigherGenusCaseBound

theorem primitive_curve_zero_card_le {U : ℕ → ℕ} (hU : HigherGenusRationalPointBound U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : ArithmeticResults.Curves2.IsCurveFunctionField ℚ K)
    (hg : 2 ≤ ArithmeticResults.Curves2.genus2 ℚ K) (hM : ArithmeticResults.Curves2.importedIsModel P t y) (hD :
        ArithmeticResults.Curves2.DegreeLe2 P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (hDataZ : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => hDataZ p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end HigherGenusCaseBound

theorem higher_genus_case_holds : HigherGenusCaseBound := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, hZeroTerm, hFiberSum⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    HigherGenusCaseBound.primitive_curve_zero_card_le hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hZeroTerm x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => hFiberSum w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis
