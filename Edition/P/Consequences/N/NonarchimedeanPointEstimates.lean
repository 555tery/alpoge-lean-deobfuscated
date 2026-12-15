/- Reading edition
Proves ultrametric inequalities for sums and differences, including equality when absolute
values differ, and applies them to a point estimate on Weierstrass curves over a valued
field.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarch_add_lt (hWitness : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x < c)
    (hy : v y < c) : v (x + y) < c :=
  (hWitness x y).trans_lt (max_lt hx hy)

private lemma nonarch_add_eq_of_lt (hWitness : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  hWitness.add_eq_left_of_lt (fun z ↦ v.map_neg z) h

private lemma nonarch_sub_le_max (hWitness : IsNonarchimedean v) (x y : K) : v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using hWitness x (-y)

private lemma nonarch_sub_eq_max_of_ne (hWitness : IsNonarchimedean v) {x y : K} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, hWitness.add_eq_max_of_ne (fun z ↦ v.map_neg z) (by rwa [v.map_neg]),
    v.map_neg]

theorem nonarch_point_estimate : XRootBoundsImplyInteriorCase := by
  classical
  intro hDegTau K _ v W hWitness ⟨hb₂, hB4, hB6_2, hbEight, hbEightNe⟩ P Q computable_bound_principle hba hA7
  have hNonzero (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨-, -, hroots, hZeroTerm, -⟩ :=
    hDegTau K v W hWitness P Q (hNonzero P hA7) (hNonzero Q (hba.trans_lt hA7)) _ _ _ _ _ rfl rfl rfl rfl rfl
  set A := v ((P + Q).xRep 0)
  set B := v ((P - Q).xRep 0)
  set β := v W.b₈
  set r := √β with hrDef2
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  set s := v (xProductNumerator W x y)
  set t := v (xSumNumerator W x y)
  set u := v (x - y) ^ 2 with huEq
  set c : ℝ → ℝ := fun z ↦ max (min z 1) r with hc
  have hpos (R : W.toAffine.Point) : truncatedXSize v W R = c (v (R.xRep 0)) := rfl
  have hβ : 0 < β := v.pos hbEightNe
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [hrDef2, Real.sqrt_lt' one_pos, one_pow]; exact hbEight
  have hrSq : r ^ 2 = β := Real.sq_sqrt hβ.le
  have hNonneg6 : 0 < b := hr.trans computable_bound_principle
  have ha0 : 0 < a := hNonneg6.trans_le hba
  have hSumNe : 0 < a * b := mul_pos ha0 hNonneg6
  have hBetaLtB : β < b := by nlinarith
  have hBetaBound : β < b ^ 2 := by nlinarith
  have hBetaLtMul : β < a * b := hBetaBound.trans_le (by nlinarith)
  have hMulBound23 : a * b < 1 := by nlinarith
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := (hWitness x y).trans (max_le le_rfl hba)
  have htwo : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using hWitness 1 1
  have ht : t = a * b := by
    have h : xSumNumerator W x y =
        W.b₂ * (x * y) + (2 * (x + y) * (x * y) + W.b₄ * (x + y) + W.b₆) := by
      unfold xSumNumerator
      ring
    have hlead : v (W.b₂ * (x * y)) = a * b := by rw [v.map_mul, hb₂, one_mul, hxy]
    change v (xSumNumerator W x y) = a * b
    rw [h, nonarch_add_eq_of_lt hWitness, hlead]
    rw [hlead]
    refine nonarch_add_lt hWitness (nonarch_add_lt hWitness ?_ ?_) (hB6_2.trans_lt hBetaLtMul)
    · have h2 := mul_le_mul htwo hsum (v.nonneg _) zero_le_one
      rw [v.map_mul, v.map_mul, hxy]
      nlinarith
    · rw [v.map_mul]
      nlinarith [mul_le_mul hB4 hsum (v.nonneg _) hβ.le]
  have hDiff3 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) = β := by
    rw [add_comm, nonarch_add_eq_of_lt hWitness]
    refine nonarch_add_lt hWitness ?_ ?_
    · rw [v.map_mul, hxy]
      nlinarith [mul_le_mul_of_nonneg_right hB4 hSumNe.le]
    · rw [v.map_mul]
      nlinarith [mul_le_mul hB6_2 hsum (v.nonneg _) hβ.le]
  have hProdBound : xProductNumerator W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold xProductNumerator
    ring
  have hsq : v ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, hxy]
  have hsle : s ≤ max ((a * b) ^ 2) β := by
    have h := nonarch_sub_le_max hWitness ((x * y) ^ 2) (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈)
    rwa [hsq, hDiff3, ← hProdBound] at h
  have hs0 : 0 ≤ s := v.nonneg _
  set M := max (a * b) (β / (a * b)) with hM
  have hrM : r ≤ M := by
    rcases le_or_gt r (a * b) with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ hSumNe]
      nlinarith
  have hM1 : M < 1 := max_lt hMulBound23 ((div_lt_one hSumNe).2 hBetaLtMul)
  have hst : c (s / t) = M := by
    rw [ht]
    by_cases hNonzero : (a * b) ^ 2 = β
    · have habEqR : a * b = r := (pow_left_inj₀ hSumNe.le hr.le two_ne_zero).1 (hNonzero.trans hrSq.symm)
      have hMr : M = r := by rw [hM, ← hNonzero, habEqR, sq, mul_div_cancel_right₀ _ hr.ne', max_self]
      have hsr : s / (a * b) ≤ r := by
        rw [div_le_iff₀ hSumNe, habEqR, ← sq, hrSq]
        simpa [← hNonzero] using hsle
      rw [hMr, hc]
      exact max_eq_right ((min_le_left _ _).trans hsr)
    · have hseq : s = max ((a * b) ^ 2) β := by
        simp only [s, hProdBound]
        rw [nonarch_sub_eq_max_of_ne hWitness (by rwa [hsq, hDiff3]), hsq, hDiff3]
      rw [hseq, ← max_div_div_right hSumNe.le, sq, mul_self_div_self, hc]
      simp only
      rw [min_eq_left hM1.le, max_eq_left hrM]
  have hOther : ∃ X, c X = b / a ∧
      ({A, B} : Multiset ℝ) = {X, s / t} := by
    rcases hba.lt_or_eq with hlt | heq
    · have hu : u = a ^ 2 := by
        rw [huEq, sub_eq_add_neg, nonarch_add_eq_of_lt hWitness (by rwa [v.map_neg])]
      have hsb : s < b ^ 2 := hsle.trans_lt (max_lt (by
        rw [mul_pow]
        exact mul_lt_of_lt_one_left (pow_pos hNonneg6 2) (pow_lt_one₀ ha0.le hA7 two_ne_zero)) hBetaBound)
      refine ⟨t / u, ?_, hroots (by rw [hu]; positivity) ?_⟩
      · have hDivLtOne : b / a < 1 := (div_lt_one ha0).2 hlt
        have hbaRel : t / u = b / a := by
          rw [ht, hu, sq, mul_div_mul_left _ _ ha0.ne']
        rw [hbaRel, hc]
        simp only
        rw [min_eq_left hDivLtOne.le, max_eq_left (computable_bound_principle.le.trans (le_div_self hNonneg6.le ha0 hA7.le))]
      · rw [hu, ht]
        exact (mul_lt_mul_of_pos_right hsb (pow_pos ha0 2)).trans_eq (by ring)
    · have hab : b / a = 1 := by rw [heq, div_self ha0.ne']
      have hc1 (X : ℝ) (hX : 1 ≤ X) : c X = b / a := by
        rw [hab, hc]
        simp only
        rw [min_eq_right hX, max_eq_left hr1.le]
      have hua : u ≤ a ^ 2 := by
        rw [huEq]
        exact pow_le_pow_left₀ (v.nonneg _) ((nonarch_sub_le_max hWitness x y).trans (max_le le_rfl hba)) 2
      rcases (sq_nonneg (v (x - y))).lt_or_eq with hu0 | hu0
      · have hsa : s < a ^ 2 := hsle.trans_lt (max_lt (by
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos ha0 2) (pow_lt_one₀ hNonneg6.le (hba.trans_lt hA7)
            two_ne_zero)) (heq ▸ hBetaBound))
        refine ⟨t / u, hc1 _ ?_, hroots hu0 ?_⟩
        · rw [one_le_div hu0, ht, heq, ← sq]
          exact hua
        · calc s * u ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hua hs0
            _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hsa (pow_pos ha0 2)
            _ = t ^ 2 := by rw [ht, heq]; ring
      · exact ⟨1, hc1 1 le_rfl, hZeroTerm hu0.symm (ht ▸ hSumNe)⟩
  obtain ⟨X, hX, hAB⟩ := hOther
  have hPSize : truncatedXSize v W P = a := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left hA7.le, max_eq_left (computable_bound_principle.trans_le hba).le]
  have hQSize3 : truncatedXSize v W Q = b := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left (hba.trans_lt hA7).le, max_eq_left computable_bound_principle.le]
  rw [TruncatedXAdditionAt, hPSize, hQSize3, min_eq_right hba, max_eq_left hba, hpos (P + Q), hpos (P - Q)]
  simpa [hX, hst] using congrArg (Multiset.map c) hAB

end ArithmeticResults
