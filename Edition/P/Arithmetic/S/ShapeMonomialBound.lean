/- Reading edition
Proves bounded integer polynomial facts for zero, one, variables, variable powers and
products, then shows the shape monomials, chart polynomials and stage factors have bounds
at level (g+2)⁴.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

namespace ShapeMonomialBound

variable {σ : Type}

private lemma mono (hL : PolynomialBoundProperties) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma bounded_X9 (hL : PolynomialBoundProperties) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma bounded_zero9 (hL : PolynomialBoundProperties) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma bounded_one10 (hL : PolynomialBoundProperties) (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma bounded_X_pow3 (hL : PolynomialBoundProperties) (i : σ) (k : ℕ) :
    Bounded2 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (bounded_X9 hL i) k

private lemma bounded_X_mul_X_pow (hL : PolynomialBoundProperties) (i i' : σ) (k : ℕ) :
    Bounded2 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (bounded_X9 hL i) (bounded_X_pow3 hL i' k)

end ShapeMonomialBound

open ShapeMonomialBound in
theorem shape_monomial_bound : ShapeMonomialBound := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded2 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (bounded_X9 hL i)
  have h0 : Bounded2 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := bounded_zero9 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact bounded_one10 hL _
  · unfold triangular
    split_ifs
    · exact hX _
    · exact h0
  · unfold kindOneTerm
    split_ifs
    · exact hX _
    · exact h0
  · unfold shiftedCoordPoly coord2 exists_uniform_multiplier_of_lifts
    have := hW f l
    exact mono hL (by omega) (bounded_X_mul_X_pow hL _ _ _)
  · unfold inverseUnitPoly exists_uniform_multiplier_of_lifts
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (bounded_X_pow3 hL _ _)
  · unfold leadingCoordPowerPoly coord2
    exact mono hL (by split_ifs <;> omega) (bounded_X_pow3 hL _ _)

end ArithmeticCore.FixedDegree2
