/- Reading edition
Bounds the logarithmic height of each coordinate by the degree times the form height and
deduces that vectors of bounded form height over a number field form a finite set.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems
public import P.Roth.N.NormalizedNumberFieldLogHeights
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace ArithmeticCore.Roth2.Subspace2

open Height

private theorem logHeightOne_le_logHeight_cons_one {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (m + 1) → K) := by
  have h : (![x i, 1] : Fin 2 → K) = (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![i.succ, 0] := by
    ext j
    fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private theorem logHeight_coord_le_deg_mul_formHeight {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ (Module.finrank ℚ K : ℝ) * formHeight2 x := by
  have hNonzero : (Fin.cons 1 x : Fin (m + 1) → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [formHeight2, normalized_log_height_identities.2 K _ _ hNonzero, mul_div_cancel₀ _ hd.ne']
  exact logHeightOne_le_logHeight_cons_one x i

theorem finite_of_formHeight_le : BoundedFormHeightFiniteness := by
  intro K _ _ m B
  have hfin : (Set.univ.pi fun _ : Fin m =>
      {t : K | logHeight₁ t ≤ (Module.finrank ℚ K : ℝ) * B}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_logHeight₁_le K _
  refine hfin.subset fun x hx i _ => ?_
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  exact (logHeight_coord_le_deg_mul_formHeight x i).trans (mul_le_mul_of_nonneg_left hx hd)

end ArithmeticCore.Roth2.Subspace2
