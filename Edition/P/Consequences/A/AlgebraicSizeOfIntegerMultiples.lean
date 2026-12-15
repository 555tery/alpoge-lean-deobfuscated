/- Reading edition
Bounds the algebraic size of normalised coordinates of an integer multiple of a group
point in terms of the original coordinate and multiplier bounds.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.B.BoundedChartArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace BoundedIntegerPointCombination

theorem exists_sized_chart_rep_zsmul {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) (S :
    ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.RationalPoint2 L} {x : Fin (S.r + 1) → L} (hx : η.Has2 x)
    (hs : ∀ l, AlgOfSize2 g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.InChart2 o z ∧ (a • η).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.exists_chart_nsmul_bounded hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, hGeneratedAux, hws⟩ := S.exists_chart_neg_bounded hG hG' (hS.mono (hG'.le_growth_iterate _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact hGeneratedAux
    · rw [← Function.iterate_add_apply]; exact hG'.iterate_growth_le_tower (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.exists_chart_sub_bounded hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.iterate_growth_le_tower (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.exists_chart_nsmul_bounded hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.iterate_growth_le_tower (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end BoundedIntegerPointCombination

open BoundedIntegerPointCombination in
theorem lift_integer_combination_size_bound : IntegerPointCombinationStatement := by
  intro G G' hIndexJ hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard hWitness hη
  have hG' : Good G := hIndexJ.1
  have hR : Size2.QuotientClosure G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.algebraic_independent_iff_rat v).1 hWitness
  have hPointwise : ∀ i, ∃ o z, S.ω.InChart2 o z ∧ (a i • η i).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3 * g + 2] g) v (z l) :=
    fun i => exists_sized_chart_rep_zsmul hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using hPointwise
  have hM : g ≤ G^[3 * g + 2] g := hG'.le_growth_iterate _ g
  obtain ⟨o', y, hy', hPy, hBoundE2⟩ :=
    S.exists_chart_sum_bounded hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', hPy, fun l => (hBoundE2 l).mono ?_⟩
  have hn : n ≤ g := by omega
  have h6 : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.val_prod_le_add (by have := hG'.thousand_le_iterate g; omega) (by have := hG'.add_le_iterate 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up h6 (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.iterate_le_jump hle).trans (by simpa using hIndexJ.2 g)

end ArithmeticResults.LogCotangent2
