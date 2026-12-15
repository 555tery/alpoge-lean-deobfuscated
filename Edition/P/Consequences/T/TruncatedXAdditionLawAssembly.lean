/- Reading edition
Proves unit-size and symmetry properties for the nonarchimedean truncated x-coordinate
size on Weierstrass curves and combines auxiliary case estimates to establish the
truncated x-size addition law.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma truncated_x_size_neg (P : W.toAffine.Point) :
    truncatedXSize v W (-P) = truncatedXSize v W P := by
  simp only [truncatedXSize, Affine.Point.xRep_neg]

private lemma truncatedXSize_eq_one_of_one_le (hW : LocalBInvariantConditions v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : truncatedXSize v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [truncatedXSize, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma truncatedXAdditionLaw_symm {P Q : W.toAffine.Point} (h : TruncatedXAdditionAt v W P Q) :
    TruncatedXAdditionAt v W Q P := by
  unfold TruncatedXAdditionAt at h ⊢
  rw [add_comm, ← neg_sub, truncated_x_size_neg, min_comm, max_comm (truncatedXSize v W Q), mul_comm]
  exact h

open Classical in
private lemma one_le_xRep_of_truncatedXSize_eq_one (hTransform6 : TruncatedXAdditionMixedCase) (hWitness : IsNonarchimedean v)
    (hW : LocalBInvariantConditions v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : truncatedXSize v W (Q + R) = 1 ∨ truncatedXSize v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have hDistEq := hTransform6 K v W hWitness hW Q R hQ hlt
  have hQLower := truncatedXSize_eq_one_of_one_le hW hQ
  obtain ⟨-, -, -, hbEight, hbEightNe⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos hbEightNe
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have hrSq : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : truncatedXSize v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have hSizeAux16 : √(v W.b₈) ≤ truncatedXSize v W R := le_max_right _ _
  have hTauNonneg : 0 < truncatedXSize v W R := hr0.trans_le hSizeAux16
  unfold TruncatedXAdditionAt at hDistEq
  rw [hQLower, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at hDistEq
  have hmax : max (truncatedXSize v W R) (v W.b₈ / truncatedXSize v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one hTauNonneg]; nlinarith)
  have key : ∀ z ∈ ({truncatedXSize v W (Q + R), truncatedXSize v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [hDistEq]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem truncatedX_addition_law : AdditionCasesImplyTruncatedXLaw := by
  classical
  intro hTransform6 hOuter hinner K _ v W hWitness hW P Q s t hs ht
  subst hs ht
  change TruncatedXAdditionAt v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine one_le_xRep_of_truncatedXSize_eq_one hTransform6 hWitness hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, truncated_x_size_neg, truncatedXSize_eq_one_of_one_le hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine one_le_xRep_of_truncatedXSize_eq_one hTransform6 hWitness hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, truncatedXSize_eq_one_of_one_le hW hP]
    unfold TruncatedXAdditionAt
    rw [truncatedXSize_eq_one_of_one_le hW hP, truncatedXSize_eq_one_of_one_le hW hQ, truncatedXSize_eq_one_of_one_le hW hsum,
      truncatedXSize_eq_one_of_one_le hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact hTransform6 K v W hWitness hW P Q hP hQ
  · exact truncatedXAdditionLaw_symm (hTransform6 K v W hWitness hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with hQReal | hQReal
    · exact hOuter K v W hWitness hW P Q hP hQReal
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with hPBound | hPBound
    · exact truncatedXAdditionLaw_symm (hOuter K v W hWitness hW Q P hQ hPBound)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W hWitness hW P Q hQReal h hP
    · exact truncatedXAdditionLaw_symm (hinner K v W hWitness hW Q P hPBound h hQ)

end ArithmeticResults
