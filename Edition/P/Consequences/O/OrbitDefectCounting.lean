/- Reading edition
If every nontrivial element of a finite group acting on a finite set fixes exactly two
points, then the orbit defects |H| − |orbit| sum to 2(|H| − 1).
-/

module

public import Mathlib

@[expose] public section

namespace ArithmeticResults

theorem orbit_defect_sum_of_two_fixed_points {H X : Type*} [Group H] [Finite H] [MulAction H X] [Finite X]
    (h2 : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) :
    ∑ᶠ ω : MulAction.orbitRel.Quotient H X, (Nat.card H - Nat.card ω.orbit) =
      2 * (Nat.card H - 1) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hle (ω : MulAction.orbitRel.Quotient H X) : Nat.card ω.orbit ≤ Nat.card H := by
    induction ω using Quotient.inductionOn' with
    | h x =>
      rw [MulAction.orbitRel.Quotient.orbit_mk]
      exact Finite.card_range_le _
  have hsum : ∑ ω : MulAction.orbitRel.Quotient H X, Nat.card ω.orbit = Nat.card X := by
    rw [← Nat.card_sigma, Nat.card_congr (MulAction.selfEquivSigmaOrbits' H X)]
  have hFixedSum : ∑ h : H, Nat.card (MulAction.fixedBy X h) =
      Fintype.card (MulAction.orbitRel.Quotient H X) * Nat.card H := by
    simp only [Nat.card_eq_fintype_card]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X
  have hfix : ∑ h : H, Nat.card (MulAction.fixedBy X h) =
      Nat.card X + 2 * (Nat.card H - 1) := by
    rw [Fintype.sum_eq_add_sum_compl 1, MulAction.fixedBy_one_eq_univ, Nat.card_univ]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, Finset.card_compl,
      Finset.card_singleton, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
    intro h hh
    exact (Nat.card_coe_set_eq _).trans (h2 h (by simpa using hh))
  have hAdd2 := Finset.sum_add_distrib (s := Finset.univ)
    (f := fun ω : MulAction.orbitRel.Quotient H X => Nat.card H - Nat.card ω.orbit)
    (g := fun ω => Nat.card ω.orbit)
  simp only [Nat.sub_add_cancel (hle _), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hsum] at hAdd2
  omega

end ArithmeticResults
