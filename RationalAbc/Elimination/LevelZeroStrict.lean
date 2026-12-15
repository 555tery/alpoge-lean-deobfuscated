import RationalAbc.Elimination.TopCoordinateSupport
import RationalAbc.Elimination.WittRepresentationPrimeShift
import RationalAbc.Elimination.FrobeniusObstruction
import RationalAbc.Certificates.Ideal
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Original level-zero derivative and slot elimination

Project 11, P.M82888 and P.M55106. Original mathematics:
Alpöge–Anonymous–Claude. Reuse the independent top-coordinate
support packet and the original strict operator representation.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

section Slot
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M82888 · lines 74–78 · w197727
theorem first_derivative_level_power [CharP K p] [Infinite K]
    (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    wittDerivative p K (Finsupp.single (⟨(l, 0), h0⟩ : WittCoordIdx dep) 1) ^ p ^ i =
      wittDerivative p K (Finsupp.single (⟨(l, i), hi⟩ : WittCoordIdx dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), witt_derivative_prime_shift l i 1 hi]


variable {y : WittCoordIdx dep} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M82888 · lines 90–123 · w612176
theorem eliminate_slot_partials [CharP K p] [Infinite K]
    (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) (hs : Q ∈ MvPolynomial.supported K {u | u ≠ y}) :
    ∃ (R : WittCoordinatePolynomial K dep) (γ' : ℝ),
      R ≠ 0 ∧ R ∈ exactWeight p dep K 1 γ' ∧ γ' ≤ γ ∧
        R ∈ derivativeIdeal p 1 Q ∧ R ∈ MvPolynomial.supported K {u | u ≠ y} ∧
        ∀ v : WittCoordIdx dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : WittMultiIndex dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : WittCoordIdx dep) 1 with hI
  have htop : (wittDerivative p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, first_derivative_level_power y.1.1 h0 y.1.2 y.2]
    exact first_derivative_omitted_top_coordinate_zero hy hs
  obtain ⟨i, hi, hne, hz⟩ := exists_last_nonzero_iterate hQ htop
  have hweight : indexWeight p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (unitWeight_single _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * indexWeight p 1 I ≤ 1 := by
    rw [hweight, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(wittDerivative p K I ^ i) Q, γ - i * indexWeight p 1 I, hne,
    derivative_pow_exactWeight I i hγ, ?_,
    derivativeIdeal_mono hi1 Q (derivative_pow_mem I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (unitWeight_nonneg I))
  · clear hi hne hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact first_derivative_preserves_omitted_top_coordinate hy _ ih
  · intro v hv
    refine partial_zero_of_first_derivatives_zero (p := p) (dep := dep) (K := K)
      (l := y.1.1) (Q := (wittDerivative p K I ^ i) Q) (fun u hu => ?_) v hv
    obtain ⟨⟨l, j⟩, hj⟩ := u
    obtain rfl : l = y.1.1 := hu
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← first_derivative_level_power y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]


end Slot

-- Project 11 · P.M00775 · lines 48–50 · w263877
def NonzeroLevelZeroDerivative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (r n : ℕ) (F : WittCoordinatePolynomial K (constantDepth r n)),
    Irreducible F → ∃ v : WittCoordIdx (constantDepth r n),
      v.1.2 = 0 ∧ wittDerivative p K (Finsupp.single v 1) F ≠ 0

-- Project 11 · P.M55106 · lines 22–36 · w336557
theorem nonzero_level_zero_derivative : NonzeroLevelZeroDerivative := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : WittCoordIdx (constantDepth r n),
      wittDerivative p K (Finsupp.single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < constantDepth r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : wittDerivative p K
        (Finsupp.single (⟨(l, 0), h0⟩ : WittCoordIdx (constantDepth r n)) 1) F = 0 := h _ rfl
    rw [← first_derivative_level_power l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    dvd_exponent_of_pderiv_zero (partial_zero_of_first_derivatives_zero (p := p) (dep := constantDepth r n)
      (K := K) (l := v.1.1) (Q := F) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := exists_frobenius_root_of_dvd_exponents F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end RationalAbcReading.Elimination
