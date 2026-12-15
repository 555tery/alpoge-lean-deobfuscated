/- Reading edition
Uses nonarchimedean subtraction and local b-invariant conditions to evaluate one auxiliary
expression and bound another when the two inputs have sufficiently small valuations.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

public section

namespace ArithmeticResults

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma valuation_sub_le_max (hWitness : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using hWitness x (-y)

private lemma local_b_invariant_aux_bounds (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : LocalBInvariantConditions v W) {x y : K} (hx : v x < 1) (hy : v y ≤ √(v W.b₈)) :
    v (xProductNumerator W x y) = v W.b₈ ∧ v (xSumNumerator W x y) ≤ max (v x * v y) (v W.b₈) := by
  obtain ⟨hb₂, hB4, hB6_2, hbEight3, hbEight⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos hbEight
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : √(v W.b₈) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hbEight3
  have ha := v.nonneg x
  have hb := v.nonneg y
  have hs1 : v (x + y) < 1 := (hWitness x y).trans_lt (max_lt hx (hy.trans_lt hr1))
  have hs0 := v.nonneg (x + y)
  have h2 : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using hWitness 1 1
  have hab : v x * v y < √(v W.b₈) := by nlinarith
  have hSumNe := mul_nonneg ha hb
  have hMulBound23 : v x * v y < 1 := hab.trans hr1
  have hRest : v ((x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y)) < v (-W.b₈) := by
    rw [v.map_neg]
    refine (valuation_sub_le_max hWitness _ _).trans_lt
      (max_lt ((valuation_sub_le_max hWitness _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · simp only [map_pow, map_mul]
      nlinarith [mul_self_lt_mul_self hSumNe hab]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₄]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₆]
  refine ⟨?_, ?_⟩
  · have h := hWitness.add_eq_right_of_lt (fun z ↦ v.map_neg z) hRest
    rwa [v.map_neg, ← sub_eq_add_neg] at h
  · rw [xSumNumerator]
    refine (hWitness _ _).trans (max_le ((hWitness _ _).trans (max_le ((hWitness _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · simp only [map_mul]
      have h2s := mul_le_mul h2 hs1.le hs0 zero_le_one
      exact le_max_of_le_left (by nlinarith [v.nonneg (2 : K)])
    · simp only [map_mul, hb₂, one_mul]
      exact le_max_left _ _
    · simp only [map_mul]
      exact le_max_of_le_right (by nlinarith [v.nonneg W.b₄])
    · exact le_max_of_le_right hB6_2

theorem local_estimate_of_b_invariant_bounds : XRootBoundsImplySmallCase := by
  unfold XRootBoundsImplySmallCase TruncatedXAdditionSmallCase
  intro hDegTau K _ v W hWitness hW P Q hP hQ
  obtain ⟨hs, ht⟩ := local_b_invariant_aux_bounds hWitness hW hP hQ
  have hβ : 0 < v W.b₈ := v.pos hW.2.2.2.2
  have hBetaLe : v W.b₈ < 1 := hW.2.2.2.1
  set r := √(v W.b₈) with hrDef
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ
  have hr : r ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : r < 1 := by rw [hrDef, Real.sqrt_lt' one_pos]; simpa using hBetaLe
  have hNonzero (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨h_eq, -, -, -, h_one⟩ :=
    hDegTau K v W hWitness P Q (hNonzero P hP) (hNonzero Q (hQ.trans_lt hr1)) _ _ _ _ _ rfl rfl rfl rfl rfl
  have hQSize3 : truncatedXSize v W Q = r := by
    rw [truncatedXSize, min_eq_left (hQ.trans hr1.le)]
    exact max_eq_right hQ
  set a := v (P.xRep 0)
  have hb := v.nonneg (Q.xRep 0)
  rw [TruncatedXAdditionAt, hQSize3]
  rcases le_or_gt a r with har | har
  · have hu : v (P.xRep 0 - Q.xRep 0) ^ 2 ≤ v W.b₈ := by
      rw [← hr]
      exact pow_le_pow_left₀ (v.nonneg _) ((valuation_sub_le_max hWitness _ _).trans (max_le har hQ)) 2
    have hab : a * v (Q.xRep 0) ≤ v W.b₈ := by nlinarith [v.nonneg (P.xRep 0)]
    obtain ⟨h1, h2⟩ := h_one (by rw [hs]; exact hβ) (by rw [hs]; exact ht.trans (max_le hab le_rfl))
      (by rw [hs]; exact hu)
    have hpos (R : W.toAffine.Point) (hR : 1 ≤ v (R.xRep 0)) : truncatedXSize v W R = 1 := by
      rw [truncatedXSize, min_eq_right hR]
      exact max_eq_left hr1.le
    have hPSize : truncatedXSize v W P = r := by
      rw [truncatedXSize, min_eq_left hP.le]
      exact max_eq_right har
    have hrSq : r * r = v W.b₈ := by rw [← sq, hr]
    rw [hPSize, hpos _ h1, hpos _ h2, min_self, max_self, div_self hr0.ne', hrSq,
      div_self hβ.ne', max_eq_right hBetaLe.le]
  · have ha0 : 0 < a := hr0.trans har
    have hdiff : v (P.xRep 0 - Q.xRep 0) = a := by
      rw [sub_eq_add_neg]
      exact hWitness.add_eq_left_of_lt (fun z ↦ v.map_neg z) (by rw [v.map_neg]; exact hQ.trans_lt har)
    have hra : r / a < 1 := (div_lt_one ha0).2 har
    have hle : a * r ≤ r / a := by
      rw [le_div_iff₀ ha0]
      have haLe : a * a < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right haLe hr0]
    have hsum : v (xSumNumerator W (P.xRep 0) (Q.xRep 0)) ≤ a * r :=
      ht.trans (max_le (by nlinarith) (by nlinarith))
    have hMulSqEq : r / a * a ^ 2 = a * r := by
      rw [div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    obtain ⟨h1, h2⟩ := h_eq (r / a) (div_pos hr0 ha0) (by rw [hdiff]; positivity)
      (by rw [hs, hdiff, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne'), hr])
      (by rw [hdiff, hMulSqEq]; exact hsum)
    have hpos (R : W.toAffine.Point) (hR : v (R.xRep 0) = r / a) : truncatedXSize v W R = r / a := by
      rw [truncatedXSize, hR, min_eq_left hra.le]
      exact max_eq_left (le_div_self hr0.le ha0 hP.le)
    have hPSize : truncatedXSize v W P = a := by
      rw [truncatedXSize, min_eq_left hP.le]
      exact max_eq_left har.le
    have hbEightDiv : v W.b₈ / (a * r) = r / a := by
      rw [← hr, div_eq_div_iff (by positivity) ha0.ne']
      ring
    rw [hPSize, hpos _ h1, hpos _ h2, min_eq_right har.le, max_eq_left har.le, hbEightDiv,
      max_eq_right hle]

end ArithmeticResults
