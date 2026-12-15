/- Reading edition
Combines the conductor count bound, the axis-curve bound and the naive height box count to
prove the derived counting bound, with exponent comparisons involving 5/6 and −1/6.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private lemma rpow_le_five_sixths {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma rpow_mul_neg_sixth {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem derived_count_assembly : ConductorCountByHeightSplit := by
  intro C hSizeAux5 hAx hMainApp n X hX S hS
  classical
  have hXZero2 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let onAxis : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (coefficientHeight q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ onAxis q
  have hcard : (S.card : ℝ) =
      (S.filter onAxis).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) onAxis,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter onAxis).card : ℝ) ≤
      zeroCoefficientCountConstant n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨hq2, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q hq2
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (rpow_le_five_sixths hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hMainApp X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hSizeAux5 n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨hQPos3, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq2, hq⟩ := Finset.mem_filter.mp hQPos3
      obtain ⟨hr, hd, hc⟩ := hS q hq2
      simp only [onAxis, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, rpow_mul_neg_sixth hXZero2]
  rw [hcard]
  push_cast [augmentedCountingBound]
  linarith

end ArithmeticResults.DiscriminantCounting
