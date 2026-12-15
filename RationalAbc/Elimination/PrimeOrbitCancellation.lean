import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Lemmas

/-!
# Weighted orbit cancellation in prime characteristic

An alternative ingredient for P.M62172, w482457 (s = 1).
Adapt the orbit-cardinality argument of Mathlib's
IsPGroup.card_modEq_card_fixedPoints to a ring-valued invariant sum.
This is a candidate auxiliary proof, not a translation of an original
declaration or a claim that the Witt prime-power identity is complete.
-/

open Fintype MulAction
open scoped BigOperators

namespace RationalAbcReading.Elimination

theorem sum_invariant_eq_sum_fixedPoints {p : ℕ} [Fact p.Prime]
    {G α R : Type} [Group G] [Fintype α] [MulAction G α]
    [CommRing R] [CharP R p] [Fintype (fixedPoints G α)]
    (hG : IsPGroup p G) (f : α → R)
    (hf : ∀ g : G, ∀ a : α, f (g • a) = f a) :
    ∑ a : α, f a = ∑ a : fixedPoints G α, f a.1 := by
  classical
  let Q := Quotient (orbitRel G α)
  let q : α → Q := Quotient.mk''
  letI : Fintype Q := Fintype.ofFinite Q
  let fbar : Q → R := Quotient.lift f (fun a b hab => by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hab)
    rw [← hg, hf])
  have key (a : α) :
      Fintype.card {x // q x = q a} = Fintype.card (orbit G a) := by
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Quotient.exact' x.2⟩
        invFun := fun x => ⟨x.1, Quotient.sound x.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
  calc
    (∑ a : α, f a) = ∑ x : Σ b : Q, {a // q a = b}, f x.2.1 := by
      exact (Fintype.sum_equiv (Equiv.sigmaFiberEquiv q) _ _ fun _ => rfl).symm
    _ = ∑ b : Q, (Fintype.card {a // q a = b} : R) * fbar b := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc
        (∑ a : {a // q a = b}, f a.1) = ∑ _a : {a // q a = b}, fbar b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (show f a.1 = fbar (q a.1) from rfl).trans (congrArg fbar a.2)
        _ = _ := by simp [nsmul_eq_mul]
    _ = ∑ a : fixedPoints G α, f a.1 := by
      symm
      refine Finset.sum_bij_ne_zero (fun a _ _ => q a.1)
        (fun _ _ _ => Finset.mem_univ _)
        (fun a₁ _ _ a₂ _ _ h =>
          Subtype.ext (mem_fixedPoints'.mp a₂.2 a₁.1 (Quotient.exact' h)))
        ?_ ?_
      · intro b _ hb
        refine Quotient.inductionOn' b (fun a ha => ?_) hb
        obtain ⟨k, hk⟩ := hG.card_orbit a
        rw [Nat.card_eq_fintype_card] at hk
        have hk0 : k = 0 := by
          by_contra hn
          apply ha
          change (Fintype.card {x // q x = q a} : R) * fbar (q a) = 0
          rw [key, hk, Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow hn, zero_mul]
        have hfixed : a ∈ fixedPoints G α :=
          mem_fixedPoints_iff_card_orbit_eq_one.2 (by rw [hk, hk0, pow_zero])
        refine ⟨⟨a, hfixed⟩, Finset.mem_univ _, ?_, rfl⟩
        intro hz
        apply ha
        change (Fintype.card {x // q x = q a} : R) * f a = 0
        rw [hz, mul_zero]
      · intro a _ _
        rw [key, mem_fixedPoints_iff_card_orbit_eq_one.mp a.2, Nat.cast_one, one_mul]
        rfl

end RationalAbcReading.Elimination
