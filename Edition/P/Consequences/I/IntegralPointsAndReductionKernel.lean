/- Reading edition
Shows that integral points form a subgroup at good reduction and identifies congruence of
two integral points with membership of their difference in the reduction kernel.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace integralReductionSubgroups

theorem aeval_sub_valuation_lt_one {E k σ : Type} [Field E] [CommRing k] [Algebra k E] (O : ValuationSubring E)
    (q : MvPolynomial σ k) (hq : ∀ α, algebraMap k E (q.coeff α) ∈ O) {x y : σ → E} (hx : ∀ i, x i ∈ O)
    (hy : ∀ i, y i ∈ O) (hxy : ∀ i, O.valuation (x i - y i) < 1) :
    O.valuation (aeval x q - aeval y q) < 1 := by
  classical
  have key : ∀ (z : σ → E) (hz : ∀ i, z i ∈ O), aeval z q = O.subtype
      (∑ m ∈ q.support, (⟨algebraMap k E (q.coeff m), hq m⟩ : O) * ∏ i ∈ m.support, (⟨z i, hz i⟩ : O) ^ m i) := by
    intro z hz
    simp only [map_sum, map_mul, map_prod, map_pow, ValuationSubring.coe_subtype]
    rw [aeval_def, eval₂_eq]
  have hres : ∀ i, IsLocalRing.residue O ⟨x i, hx i⟩ = IsLocalRing.residue O ⟨y i, hy i⟩ := fun i => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hxy i
  rw [key x hx, key y hy, ← map_sub, ValuationSubring.coe_subtype]
  refine (O.valuation_lt_one_iff _).1 ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, hres]

variable {S : ProductCompatibility} {O : ValuationSubring S.E}

theorem integral_rep_of_congruent {x y : Fin (S.r + 1) → S.E} (hx : S.isNormalizedIntegral O x)
    (hxy : ∀ l, O.valuation (x l - y l) < 1) : S.isNormalizedIntegral O y := by
  obtain ⟨hXIntegral, o, ho, hxo⟩ := hx
  have hy : ∀ l, y l = x l - (x l - y l) := fun l => by ring
  refine ⟨fun l => ?_, o, ho, ?_⟩
  · rw [hy l, ← O.valuation_le_one_iff]
    exact Valuation.map_sub_le _ ((O.valuation_le_one_iff _).2 (hXIntegral l)) (hxy l).le
  · rw [hy o, Valuation.map_sub_eq_of_lt_left _ (by rw [hxo]; exact hxy o), hxo]

theorem exists_ne_zero_of_integral_rep {x : Fin (S.r + 1) → S.E} (hx : S.isNormalizedIntegral O x) : ∃ l, x l ≠ 0 := by
  obtain ⟨-, o, -, hxo⟩ := hx
  exact ⟨o, fun h => by simp [h] at hxo⟩

theorem has_difference_of_integral_law {p q : S.G.RationalPoint2 S.E} {x y} (hp : p.Has2 x) (hq : q.Has2 y) {j : Fin S.G.n}
    (h : S.isNormalizedIntegral O fun l => aeval (Sum.elim x y) (S.G.law j l)) :
    (p - q).Has2 fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  obtain ⟨l, hl⟩ := exists_ne_zero_of_integral_rep h
  exact S.G.sound _ p q x y hp hq j l hl

theorem congruent_refl_of_integral {p : S.G.RationalPoint2 S.E} (hp : S.Integral O p) : S.reducesTo2 O p p := by
  obtain ⟨x, hx, hxp⟩ := hp
  exact ⟨x, x, hx, hx, hxp, fun l => by simp⟩

theorem congruent_symm {p q : S.G.RationalPoint2 S.E} (h : S.reducesTo2 O p q) : S.reducesTo2 O q p := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := h
  exact ⟨y, x, hy, hx, integral_rep_of_congruent hxp hxy, fun l => by rw [Valuation.map_sub_swap]; exact hxy l⟩

theorem integral_left_of_congruent {p q : S.G.RationalPoint2 S.E} (h : S.reducesTo2 O p q) : S.Integral O p := by
  obtain ⟨x, -, hx, -, hxp, -⟩ := h
  exact ⟨x, hx, hxp⟩

theorem congruent_sub (hO : S.IntegralGroupLaw O) {p p' q q' : S.G.RationalPoint2 S.E} (hp : S.reducesTo2 O p p')
    (hq : S.reducesTo2 O q q') : S.reducesTo2 O (p - q) (p' - q') := by
  obtain ⟨x, x', hx, hx', hxp, hxx⟩ := hp
  obtain ⟨y, y', hy, hy', hyp, hYY⟩ := hq
  obtain ⟨j, hj⟩ := hO.2.2 p q x y hx hy hxp hyp
  have hxIntegral2 := integral_rep_of_congruent hxp hxx
  have hyIntegral2 := integral_rep_of_congruent hyp hYY
  have hApprox2 : ∀ l, O.valuation (aeval (Sum.elim x y) (S.G.law j l) - aeval (Sum.elim x' y') (S.G.law j l)) < 1 :=
    fun l => aeval_sub_valuation_lt_one O _ (fun α => hO.1 j l α) (fun s => by cases s <;> simp [hxp.1, hyp.1])
      (fun s => by cases s <;> simp [hxIntegral2.1, hyIntegral2.1]) (fun s => by cases s <;> simp [hxx, hYY])
  exact ⟨_, _, has_difference_of_integral_law hx hy hj, has_difference_of_integral_law hx' hy'
      (integral_rep_of_congruent hj hApprox2), hj, hApprox2⟩

theorem integral_sub2 (hO : S.IntegralGroupLaw O) {p q : S.G.RationalPoint2 S.E} (hp : S.Integral O p) (hq : S.Integral O q) :
    S.Integral O (p - q) :=
  integral_left_of_congruent (congruent_sub hO (congruent_refl_of_integral hp) (congruent_refl_of_integral hq))

end integralReductionSubgroups

open integralReductionSubgroups in
theorem integral_and_reduction_subgroups : integralReductionSubgroups := by
  intro S O hO
  have h0 : S.reducesTo2 O 0 0 := congruent_refl_of_integral hO.2.1
  refine ⟨AddSubgroup.ofSub {p | S.Integral O p} ⟨0, hO.2.1⟩ fun p hp q hq => ?_,
    AddSubgroup.ofSub {p | S.reducesTo2 O p 0} ⟨0, h0⟩ fun p hp q hq => ?_,
    fun p => Iff.rfl, fun p => Iff.rfl, fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [sub_eq_add_neg] using integral_sub2 hO hp hq
  · simpa [sub_eq_add_neg] using congruent_sub hO hp hq
  · have h' := congruent_sub hO (congruent_refl_of_integral (S := S) hp) h
    simp only [sub_sub_cancel, sub_zero] at h'
    exact congruent_symm h'
  · have h' := congruent_sub hO h (congruent_refl_of_integral (S := S) hq)
    rw [sub_self] at h'
    exact h'

end ArithmeticResults.LogCotangent2
