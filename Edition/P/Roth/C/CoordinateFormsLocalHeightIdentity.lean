/- Reading edition
Studies the sum and coordinate linear forms, proving independence after omitting one, dot
product formulas, and a place-by-place logarithmic identity used to bound local
contributions for nonvanishing unit sums.
-/

module
public import P.Roth.P.PolynomialExponentialSumBounds
public import P.Roth.P.ProductFormulaAndDeterminantHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem coordinate_forms_omit_one_indep (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => sumAndCoordinateForms (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hGk, hGSucc⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • sumAndCoordinateForms (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hGk, zero_smul, zero_add]
    simpa only [hGSucc] using hg
  have hSumZero : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, sumAndCoordinateForms, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hGk
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hSumZero s
      rw [hGk, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hSumZero j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hGSucc i]
  exact hG _

theorem sum_form_dot_eq_sum {m : ℕ} (y : Fin m → K) : sumAndCoordinateForms m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, sumAndCoordinateForms]

theorem coordinate_form_succ_dot_eq {m : ℕ} (y : Fin m → K) (j : Fin m) :
    sumAndCoordinateForms m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, sumAndCoordinateForms, Fin.succ_ne_zero, Fin.succ_inj]

theorem sum_succ_above_eq_sum_succ_add {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem sum_log_place_ratios_eq_log_height {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (finiteNorm2 v y / v (y j)) = m * Real.log (relativeMultiplicativeHeight y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v hWitness
    by_contra h
    exact hWitness (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < finiteNorm2 v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have hValOne : ∀ v, v ∉ U → finiteNorm2 v y = 1 := fun v hWitness =>
    finite_norm_eq_one_of_nonzero_coords_unit hy0 v fun i _ => hU i v hWitness
  have hoff : ∀ v, v ∉ T → ∀ j, finiteNorm2 v y = v (y j) := by
    intro v hWitness j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact hWitness (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold finiteNorm2
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := log_relative_height_eq_sum_log_norms y U hI hF hValOne
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (y j))) +
      ∑ v ∈ T, Real.log (finiteNorm2 v y / v (y j)) = Real.log (relativeMultiplicativeHeight y) := by
    intro j
    have hP := sum_log_places_eq_zero4 (hy j) U (fun v hWitness => hU j v hWitness)
    have hLogSumEq2 : ∑ v ∈ U \ T, Real.log (finiteNorm2 v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v hWitness => by rw [hoff v (Finset.mem_sdiff.mp hWitness).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (finiteNorm2 v y / v (y j)) =
        ∑ v ∈ T, Real.log (finiteNorm2 v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, hLogSumEq2, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (finiteNorm2 v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (finiteNorm2 v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem unit_sum_local_height_bound : infinitePlaceSumFrameBound := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = infiniteNorm2 w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => coordinate_forms_omit_one_indep m _,
      fun _ _ => coordinate_forms_omit_one_indep m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm2 w' y /
      w' (sumAndCoordinateForms m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm2 w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := sum_succ_above_eq_sum_succ_add
      (fun r => (w'.mult : ℝ) * Real.log (infiniteNorm2 w' y / w' (sumAndCoordinateForms m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [coordinate_form_succ_dot_eq, sum_form_dot_eq_sum]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, coordinate_form_succ_dot_eq, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, sum_form_dot_eq_sum, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (finiteNorm2 v y / v (sumAndCoordinateForms m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finiteNorm2 v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, coordinate_form_succ_dot_eq]
  have key := sum_log_place_ratios_eq_log_height y hy T hT hm0
  unfold frameProximitySum absoluteLogProjectiveHeight
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end ArithmeticCore.Roth2.Subspace2
