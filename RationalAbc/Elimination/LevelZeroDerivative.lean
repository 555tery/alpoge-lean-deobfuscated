import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Elimination.FrobeniusObstruction
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# First Witt derivatives and the Frobenius obstruction

Project 11, P.M55106:22–36, P.M82888:72–77.
Original mathematics: Alpöge–Anonymous–Claude.

The first coefficient derivatives have a triangular change of basis
relative to ordinary partial derivatives, with diagonal entries one.
Prove the change of basis by the coefficient product rule and descend
through the coordinate levels. This adapts the original passage to
ordinary derivatives. The remaining original prime-power identity
(P.M62172) is an explicit premise, not an axiom or an asserted proof.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 48–50
def NonzeroLevelZeroDerivative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ) (F : WittCoordinatePolynomial K (constantDepth r n)),
    Irreducible F → ∃ v : WittCoordIdx (constantDepth r n), v.1.2 = 0 ∧ wittDerivative p K (single v 1) F ≠ 0

section FirstDerivatives

variable {p : ℕ} [Fact p.Prime] {r n : ℕ} {K : Type} [Field K]

private theorem coeff_first_mul {σ R : Type} [CommRing R] (v : σ) (F G : MvPolynomial σ R) :
    (F * G).coeff (Finsupp.single v 1) =
      F.coeff 0 * G.coeff (Finsupp.single v 1) +
      F.coeff (Finsupp.single v 1) * G.coeff 0 := by
  classical
  rw [MvPolynomial.coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]

private theorem first_witt_mul (v : WittCoordIdx (constantDepth r n))
    (F G : WittCoordinatePolynomial K (constantDepth r n)) :
    wittDerivative p K (Finsupp.single v 1) (F * G) =
      F * wittDerivative p K (Finsupp.single v 1) G +
      wittDerivative p K (Finsupp.single v 1) F * G := by
  rw [wittDerivative_eq_coeff, map_mul, coeff_first_mul]
  have h₁ : (expandAtSum p (constantDepth r n) K F).coeff 0 = F := by
    rw [← wittDerivative_eq_coeff, derivative_zero] <;> rfl
  have h₂ : (expandAtSum p (constantDepth r n) K G).coeff 0 = G := by
    rw [← wittDerivative_eq_coeff, derivative_zero] <;> rfl
  rw [h₁, h₂, ← wittDerivative_eq_coeff, ← wittDerivative_eq_coeff]

-- Adapted passage to ordinary partial derivatives (P.M55106:31–33).
theorem first_witt_chain_rule (v : WittCoordIdx (constantDepth r n))
    (F : WittCoordinatePolynomial K (constantDepth r n)) :
    wittDerivative p K (Finsupp.single v 1) F =
      ∑ u : WittCoordIdx (constantDepth r n),
        pderiv u F * wittDerivative p K (Finsupp.single v 1) (X u) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [wittDerivative_eq_coeff]
    have hc : expandAtSum p (constantDepth r n) K (C c) = C (C c) :=
      (expandAtSum p (constantDepth r n) K).commutes c
    rw [hc]
    simp [coeff_C, Finsupp.single_ne_zero]
  | add F G hF hG =>
    simp only [map_add, hF, hG, add_mul, Finset.sum_add_distrib]
  | mul_X F u hF =>
    rw [first_witt_mul, hF, Finset.sum_mul]
    simp only [pderiv_mul, add_mul, Finset.sum_add_distrib]
    have hsingle : (∑ b : WittCoordIdx (constantDepth r n),
        F * pderiv b (X u) * wittDerivative p K (Finsupp.single v 1) (X b)) =
        F * wittDerivative p K (Finsupp.single v 1) (X u) := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu
        rw [pderiv_X_of_ne (Ne.symm hbu), mul_zero, zero_mul]
      · simp
    rw [hsingle, add_comm (F * wittDerivative p K (Finsupp.single v 1) (X u))]
    congr 1
    exact Finset.sum_congr rfl (fun b _ => by ring)

-- Adapted triangular descent replacing the use of w279293 in P.M55106.
theorem all_partials_zero_of_first_witt_zero
    (F : WittCoordinatePolynomial K (constantDepth r n))
    (h : ∀ v : WittCoordIdx (constantDepth r n),
      wittDerivative p K (Finsupp.single v 1) F = 0) :
    ∀ v : WittCoordIdx (constantDepth r n), pderiv v F = 0 := by
  classical
  have hdesc : ∀ k : ℕ, ∀ v : WittCoordIdx (constantDepth r n),
      n - v.1.2 = k → pderiv v F = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      have hsum := first_witt_chain_rule (p := p) v F
      rw [h v] at hsum
      rw [Finset.sum_eq_single v] at hsum
      · have hvv : wittDerivative p K (Finsupp.single v 1) (X v) = 1 := by
          rw [wittDerivative_eq_coeff, expand_linear_coeff,
            carry_linear_coeff_zero (u := v) (v := v) (by simp [earlierCoordinates])]
          simp
        rw [hvv, mul_one] at hsum
        exact hsum.symm
      · intro u _ huv
        by_cases hlt : v ∈ earlierCoordinates u
        · have hlt' : v.1.2 < u.1.2 := hlt.2
          have hu' : u.1.2 < n := u.2
          rw [ih (n - u.1.2) (by omega) u rfl, zero_mul]
        · have hz : wittDerivative p K (Finsupp.single v 1) (X u) = 0 := by
            rw [wittDerivative_eq_coeff, expand_linear_coeff, if_neg huv,
              carry_linear_coeff_zero hlt, zero_add]
          rw [hz, mul_zero]
      · simp
  exact fun v => hdesc _ v rfl

end FirstDerivatives

-- Explicit remaining original identity, P.M82888:72–77 (from P.M62172).
def WittPrimePowerIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (r n : ℕ) (v : WittCoordIdx (constantDepth r n)) (h0 : 0 < n),
    wittDerivative p K (Finsupp.single (⟨(v.1.1, 0), h0⟩ : WittCoordIdx (constantDepth r n)) 1) ^ (p ^ v.1.2) =
      wittDerivative p K (Finsupp.single v 1)

-- Project 11 · P.M55106 · lines 22–36 · adapted (identity explicit)
theorem nonzero_level_zero_derivative_of_prime_power
    (hshift : WittPrimePowerIdentity) : NonzeroLevelZeroDerivative := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : WittCoordIdx (constantDepth r n),
      wittDerivative p K (Finsupp.single v 1) F = 0 := by
    intro v
    have h0 : 0 < n := Nat.zero_lt_of_lt v.2
    have hz := h (⟨(v.1.1, 0), h0⟩ : WittCoordIdx (constantDepth r n)) rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero v.1.2 (Fact.out : p.Prime).ne_zero)
    rw [← hshift p K r n v h0, hk, pow_succ, Module.End.mul_apply, hz, map_zero]
  obtain ⟨v, hv⟩ := irreducible_has_nonzero_partial (p := p) F hF
  exact hv (all_partials_zero_of_first_witt_zero F hD v)

end RationalAbcReading.Elimination
