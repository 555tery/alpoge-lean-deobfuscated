/- Reading edition
Converts archimedean and nonarchimedean bounds on coordinates into a logarithmic height
bound in terms of the height of a vector with a prepended 1.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open NumberField Height Module AdmissibleAbsValues

namespace HeightFromPlaceBounds

lemma nonarch_sup_abs_eventually_eq_one {F : Type} [Field F] [AdmissibleAbsValues F] {ι : Type} [Finite ι] {x : ι → F}
    (hx : x ≠ 0) : (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := F) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

lemma max_one_sup_le_sup_prepend {F : Type} [Field F] {κ : Type} [Fintype κ] (v : AbsoluteValue F ℝ) (b : κ → F) :
    max 1 (⨆ i, v (b i)) ≤ ⨆ j, v (Sum.elim (fun _ : Unit => (1 : F)) b j) := by
  have hbdd : BddAbove (Set.range fun j => v (Sum.elim (fun _ : Unit => (1 : F)) b j)) :=
    Finite.bddAbove_range _
  refine max_le ?_ ?_
  · simpa using le_ciSup hbdd (Sum.inl ())
  · exact Real.iSup_le (fun i => by simpa using le_ciSup hbdd (Sum.inr i))
      (Real.iSup_nonneg fun j => v.nonneg _)

end HeightFromPlaceBounds

open HeightFromPlaceBounds in
theorem height_from_place_bounds_holds : HeightFromPlaceBounds := by
  intro F _ _ ι κ _ _ u b A E hA hSup4 hnon
  set w : Unit ⊕ κ → F := Sum.elim (fun _ => 1) b
  have hNonneg : 0 < A := by linarith
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    have h1 := logHeight_nonneg w
    have h2 : 0 ≤ Real.log A := Real.log_nonneg hA
    positivity
  have hw0 : w ≠ 0 := fun h => one_ne_zero (congrFun h (Sum.inl ()))
  have hM (v : AbsoluteValue F ℝ) : 0 ≤ ⨆ j, v (w j) := Real.iSup_nonneg fun j => v.nonneg _
  have hPowBound8 (v : AbsoluteValue F ℝ) : max 1 (⨆ i, v (b i)) ^ E ≤ (⨆ j, v (w j)) ^ E :=
    pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_one_sup_le_sup_prepend v b) E
  have hArchBound2 : ∀ v ∈ archAbsVal (K := F), ⨆ k, v (u k) ≤ A * (⨆ j, v (w j)) ^ E := fun v hWitness =>
    Real.iSup_le (fun k => (hSup4 v hWitness k).trans (mul_le_mul_of_nonneg_left (hPowBound8 v) hNonneg.le))
      (mul_nonneg hNonneg.le (pow_nonneg (hM v) E))
  have h1 : (archAbsVal.map fun v => ⨆ k, v (u k)).prod ≤
      A ^ finrank ℚ F * (archAbsVal.map fun v => ⨆ j, v (w j)).prod ^ E := by
    calc _ ≤ (archAbsVal.map fun v => A * (⨆ j, v (w j)) ^ E).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun k => v.nonneg _) hArchBound2
      _ = _ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_pow,
          ← totalWeight, totalWeight_eq_finrank]
  have h2 : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k, v.val (u k) ≤
      (∏ᶠ v : nonarchAbsVal (K := F), ⨆ j, v.val (w j)) ^ E := by
    rw [finprod_pow (nonarch_sup_abs_eventually_eq_one hw0)]
    exact finprod_le_finprod₀ (nonarch_sup_abs_eventually_eq_one hu) (fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      ((nonarch_sup_abs_eventually_eq_one hw0).pow E) fun v =>
        Real.iSup_le (fun k => (hnon v.val v.2 k).trans (hPowBound8 v.val)) (pow_nonneg (hM _) E)
  have hu' : mulHeight u ≤ A ^ finrank ℚ F * mulHeight w ^ E := by
    rw [Height.mulHeight_eq hu, Height.mulHeight_eq hw0, mul_pow, ← mul_assoc]
    exact mul_le_mul h1 h2 (finprod_nonneg fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      (mul_nonneg (pow_nonneg hNonneg.le _) (pow_nonneg (Multiset.prod_nonneg fun x hx => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx; exact hM v) _))
  calc logHeight u = Real.log (mulHeight u) := rfl
    _ ≤ Real.log (A ^ finrank ℚ F * mulHeight w ^ E) := Real.log_le_log (mulHeight_pos u) hu'
    _ = _ := by
      rw [Real.log_mul (pow_pos hNonneg _).ne' (pow_pos (mulHeight_pos w) E).ne', Real.log_pow, Real.log_pow]
      rfl

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
