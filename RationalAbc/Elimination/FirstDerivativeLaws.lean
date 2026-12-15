import RationalAbc.Certificates.Derivative
import RationalAbc.Elimination.FrobeniusObstruction
import Mathlib

/-!
# First Witt derivatives and the level-zero obstruction

Original mathematics: Alpöge–Anonymous–Claude, project 11.
Translate the ordinary partial-derivative expansion and the induction
through the triangular coefficient matrix (P.M44118). The power iteration
and final irreducibility argument are those of P.M82888 and P.M55106.
The two still-untranslated identities, the first-derivative triangular
coefficients and the prime power shift, are explicit hypotheses of the
conditional corollary; they are not axioms or claimed proved here.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

section FirstDerivative
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M44118 · lines 311–315
private theorem first_derivative_mul (v : WittCoordIdx dep) (Q R : WittCoordinatePolynomial K dep) :
    wittDerivative p K (single v 1) (Q * R) =
      wittDerivative p K (single v 1) Q * R + Q * wittDerivative p K (single v 1) R := by
  rw [derivative_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [derivative_zero, add_comm]

-- Project 11 · P.M44118 · lines 317–338
theorem first_derivative_partial_sum (v : WittCoordIdx dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K (single v 1) Q =
      ∑ u : WittCoordIdx dep, wittDerivative p K (single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : WittMultiIndex dep) ≠ single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [wittDerivative_eq_coeff, AlgHom.commutes]
    change (C (C c) : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [first_derivative_mul, hQ, Finset.sum_mul]
    have h : Q * wittDerivative p K (single v 1) (X u) =
        ∑ t : WittCoordIdx dep, wittDerivative p K (single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

-- The two coefficient identities used in P.M44118:340–356.
-- Project 11 · P.M44118 · lines 294–297 · adapted
def FirstDerivativeTriangular (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : Prop :=
  ∀ v u : WittCoordIdx dep,
    (u = v → wittDerivative p K (single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → wittDerivative p K (single v 1) (X u) = 0)

-- Project 11 · P.M44118 · lines 340–356 · adapted
-- Supply the still-pending triangular coefficient identities explicitly.
theorem partial_zero_of_first_derivatives_zero
    (tri : FirstDerivativeTriangular p K dep) {l : ι} {Q : WittCoordinatePolynomial K dep}
    (h : ∀ v : WittCoordIdx dep, v.1.1 = l → wittDerivative p K (single v 1) Q = 0)
    (v : WittCoordIdx dep) (hv : v.1.1 = l) : pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := first_derivative_partial_sum (p := p) v Q
    rw [h v hv, Finset.sum_eq_single v, (tri v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(tri v u).2 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans hv
        have hlevel : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun he =>
          hu (Subtype.ext (Prod.ext hlt.1 he.symm))
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end FirstDerivative

-- The s=1 instance of P.M62172: w482457.
def FirstDerivativePrimeShift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : Prop :=
  ∀ (l : ι) (i : ℕ) (hi : i + 1 < dep l),
    wittDerivative p K (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) 1) ^ p =
      wittDerivative p K (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) 1)

-- Project 11 · P.M82888 · w197727 · adapted
theorem first_derivative_level_power {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (shift : FirstDerivativePrimeShift p K dep)
    (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    wittDerivative p K (single (⟨(l, 0), h0⟩ : WittCoordIdx dep) 1) ^ p ^ i =
      wittDerivative p K (single (⟨(l, i), hi⟩ : WittCoordIdx dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), shift l i hi]

-- Project 11 · P.M00775 · lines 48–50
def NonzeroLevelZeroDerivative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (r n : ℕ) (F : WittCoordinatePolynomial K (constantDepth r n)),
    Irreducible F → ∃ v : WittCoordIdx (constantDepth r n),
      v.1.2 = 0 ∧ wittDerivative p K (single v 1) F ≠ 0

-- Project 11 · P.M55106 · lines 22–36 · adapted
-- The original two dependencies are exposed until their translations land.
theorem nonzero_level_zero_derivative_of_laws
    (tri : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
      (r n : ℕ), FirstDerivativeTriangular p K (constantDepth r n))
    (shift : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
      (r n : ℕ), FirstDerivativePrimeShift p K (constantDepth r n)) :
    NonzeroLevelZeroDerivative := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : WittCoordIdx (constantDepth r n), wittDerivative p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < constantDepth r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : wittDerivative p K (single (⟨(l, 0), h0⟩ : WittCoordIdx (constantDepth r n)) 1) F = 0 := h _ rfl
    rw [← first_derivative_level_power (shift p K r n) l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  obtain ⟨v, hv⟩ := irreducible_has_nonzero_partial (p := p) F hF
  exact hv (partial_zero_of_first_derivatives_zero (tri p K r n) (fun u _ => hD u) v rfl)

end RationalAbcReading.Elimination
