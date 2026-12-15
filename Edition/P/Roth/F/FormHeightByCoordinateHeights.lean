/- Reading edition
Bounds the height of a form by the sum of its coordinate heights and shows that it
dominates the affine height, including for the zero vector.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs
public import P.Roth.N.NormalizedNumberFieldLogHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

open NumberField

private theorem logHeight_le_sum_logHeight_one2 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  classical
  set z : (a : Fin n) → Fin 2 → K := fun a => ![x a, 1]
  have hZNe : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h 1
    simp [z] at this
  have hMulHeightEq := Height.mulHeight_fun_prod_eq hZNe
  set g : Fin n → ((a : Fin n) → Fin 2) := fun i a => if a = i then 0 else 1
  have hx : x = (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) ∘ g := by
    funext i
    simp only [Function.comp, g, z]
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hle : Height.mulHeight x ≤ ∏ a, Height.mulHeight₁ (x a) := by
    calc Height.mulHeight x
        ≤ Height.mulHeight (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) := by
          conv_lhs => rw [hx]
          exact Height.mulHeight_comp_le _ _
      _ = ∏ a, Height.mulHeight (z a) := hMulHeightEq
      _ = ∏ a, Height.mulHeight₁ (x a) := by simp [z, Height.mulHeight₁_eq_mulHeight]
  rw [Height.logHeight_eq_log_mulHeight]
  simp_rw [Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun a _ => Height.mulHeight₁_ne_zero _)]
  exact Real.log_le_log (Height.mulHeight_pos _) hle

private theorem cons_one_ne_zero {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (Fin.cons 1 x : Fin (n + 1) → K) ≠ 0 := fun h => by
  simpa using congrFun h 0

private theorem formHeight_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ formHeight2 x := by
  unfold formHeight2
  rw [normalized_log_height_identities.2 K _ _ (cons_one_ne_zero x)]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem affine_height_zero {K : Type} [Field K] [NumberField K] {n : ℕ} :
    absoluteLogProjectiveHeight (0 : Fin n → K) = 0 := by
  have hinf : ∀ w : InfinitePlace K, infiniteNorm2 w (0 : Fin n → K) = 0 := fun w => by
    simp [infiniteNorm2, Real.iSup_const_zero]
  have hProdZero : ∏ w : InfinitePlace K, infiniteNorm2 w (0 : Fin n → K) ^ w.mult = 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hinf w]; exact zero_pow w.mult_ne_zero)
  simp [absoluteLogProjectiveHeight, relativeMultiplicativeHeight, hProdZero]

theorem form_and_affine_height_bounds : FormHeightComparisonSpec := by
  intro K _ _ n x
  constructor
  · unfold formHeight2
    rw [normalized_log_height_identities.2 K _ _ (cons_one_ne_zero x)]
    simp_rw [normalized_log_height_identities.1 K]
    rw [← Finset.sum_div]
    gcongr
    refine (logHeight_le_sum_logHeight_one2 _).trans ?_
    rw [Fin.sum_univ_succ]
    simp [Height.logHeight₁_one]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [affine_height_zero]
      exact formHeight_nonneg _
    · unfold formHeight2
      rw [normalized_log_height_identities.2 K _ _ hx, normalized_log_height_identities.2 K _ _ (cons_one_ne_zero x)]
      gcongr
      have hcomp : x = (Fin.cons 1 x : Fin (n + 1) → K) ∘ Fin.succ := by
        funext i
        simp
      conv_lhs => rw [hcomp]
      exact Height.logHeight_comp_le _ _

end ArithmeticCore.Roth2.Subspace2
