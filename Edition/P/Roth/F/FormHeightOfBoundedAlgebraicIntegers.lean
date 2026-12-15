/- Reading edition
Combines finite place bounds for algebraic integers with uniform bounds on complex
embeddings to show that the form height is at most log R.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

private theorem finite_place_le_one_of_integral {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem form_height_le_log_of_place_bounds {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : formHeight2 x ≤ Real.log B := by
  classical
  unfold formHeight2 affineHeight2
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have hStep13 : ∀ v : FinitePlace K, finiteNorm2 v y = 1 := by
    intro v
    unfold finiteNorm2
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have hNormBounds : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm2 w y ∧ infiniteNorm2 w y ≤ B := by
    intro w
    unfold infiniteNorm2
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, finiteNorm2 v y) = 1 := by
    simp only [hStep13, finprod_one]
  have hrel : relativeLogHeight2 y ≤ B ^ Module.finrank ℚ K := by
    unfold relativeLogHeight2
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm2 w y := fun w => by linarith [(hNormBounds w).1]
    gcongr with w hw <;>
      first | exact (hNormBounds w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have hHeightPos2 : 0 < relativeLogHeight2 y := by
    unfold relativeLogHeight2
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(hNormBounds w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (relativeLogHeight2 y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hHeightPos2 hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _


theorem form_height_le_log_of_house_bound : FormHeightLeLogHouseSpec := by
  intro K _ _ n R x hR hx
  refine form_height_le_log_of_place_bounds x (fun v i => finite_place_le_one_of_integral v (hx i).1) hR
    (fun w i => ?_)
  rw [← w.norm_embedding_eq]
  exact (hx i).2 w.embedding

end ArithmeticCore.Roth2.Subspace2
