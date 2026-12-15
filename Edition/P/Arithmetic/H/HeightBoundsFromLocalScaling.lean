/- Reading edition
Derives an upper bound on logarithmic height and a lower bound on the scaling sum from
uniform place bounds on scaled coordinates.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ParameterHeightAssembly
open NumberField Module Height

theorem height_bounds_of_scaled_coordinates (hl : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] {n q m : ℕ}
    (σ : Fin (n + 1) → F) (β : Fin q → F) (c : IndexSet F → Fin q) (N : ℕ+) (hσ : σ 0 ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hb : ∀ (w : IndexSet F) l, w.norm (σ l * β (c w) ^ m) ≤ w.bound N) :
    logHeight σ ≤ m * (∑ᶠ w : IndexSet F, -Real.log (w.norm (β (c w)))) + 2 * finrank ℚ F * Real.log (N : ℕ) ∧
      -(2 * finrank ℚ F * Real.log (N : ℕ)) ≤ m * ∑ᶠ w : IndexSet F, -Real.log (w.norm (β (c w))) := by
  obtain ⟨hmul, -, hNormAux, hsum, hHeight⟩ := hl F
  have hpos : ∀ (w : IndexSet F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hmul w x x).2.2.1 fun h => hx (((hmul w x x).2.2.2.1).1 h.symm)
  have hNormOne : ∀ w : IndexSet F, w.norm 1 = 1 := by
    intro w
    have h := (hmul w 1 1).1
    rw [mul_one] at h
    have h0 := (hpos w 1 one_ne_zero).ne'
    exact mul_left_cancel₀ h0 (by rw [mul_one, ← h])
  have hNormPow : ∀ (w : IndexSet F) (x : F) (k : ℕ), w.norm (x ^ k) = w.norm x ^ k := by
    intro w x k
    induction k with
    | zero => simp [hNormOne]
    | succ k ih => rw [pow_succ, (hmul w _ _).1, ih, pow_succ]
  have hb' : ∀ (w : IndexSet F) l, w.norm (σ l) * w.norm (β (c w)) ^ m ≤ w.bound N := fun w l => by
    simpa [(hmul w _ _).1, hNormPow] using hb w l
  have hfin : ∀ x : F, x ≠ 0 → (fun w : IndexSet F => Real.log (w.norm x)).support.Finite := fun x hx =>
    (hNormAux x hx).1.subset fun w hw h => hw (by simp [h])
  have hL : (fun w : IndexSet F => Real.log (w.norm (β (c w)))).support.Finite :=
    (Set.finite_iUnion fun i => hfin (β i) (hβ i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, hw⟩
  have hNegLogSupportFin : (fun w : IndexSet F => (m : ℝ) * -Real.log (w.norm (β (c w)))).support.Finite :=
    hL.subset fun w hw h => hw (by simp only at h; simp [h])
  have hNCastNeZero : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB : (fun w : IndexSet F => Real.log (w.bound N)).support.Finite :=
    (hNormAux _ hNCastNeZero).1.subset fun w hw h => hw (by
      simp [IndexSet.bound, h])
  have hLogLeBound : ∀ w : IndexSet F, Real.log (w.norm (σ 0)) + m * Real.log (w.norm (β (c w))) ≤ Real.log (w.bound N) := by
    intro w
    have h0 := hpos w _ hσ
    have h1 := pow_pos (hpos w _ (hβ (c w))) m
    rw [← Real.log_pow, ← Real.log_mul h0.ne' h1.ne']
    exact Real.log_le_log (mul_pos h0 h1) (hb' w 0)
  have hLogSupportFin : (fun w : IndexSet F => (m : ℝ) * Real.log (w.norm (β (c w)))).support.Finite :=
    hL.subset fun w hw h => hw (by simp only at h; simp [h])
  have hFinSumLower := finsum_le_finsum (((hfin _ hσ).union hLogSupportFin).subset (Function.support_add _ _)) hB hLogLeBound
  rw [finsum_add_distrib (hfin _ hσ) hLogSupportFin, (hNormAux _ hσ).2, hsum, ← mul_finsum] at hFinSumLower
  have hsup : ∀ w : IndexSet F, 0 < ⨆ l, w.norm (σ l) := fun w =>
    lt_of_lt_of_le (hpos w _ hσ) (le_ciSup (Set.finite_range fun l => w.norm (σ l)).bddAbove 0)
  have hLogSupLe : ∀ w : IndexSet F,
      Real.log (⨆ l, w.norm (σ l)) ≤ Real.log (w.bound N) + m * -Real.log (w.norm (β (c w))) := by
    intro w
    have h1 := pow_pos (hpos w _ (hβ (c w))) m
    have hle : (⨆ l, w.norm (σ l)) ≤ w.bound N / w.norm (β (c w)) ^ m :=
      ciSup_le fun l => (le_div_iff₀ h1).2 (hb' w l)
    have hB0 : 0 < w.bound N := lt_of_lt_of_le (mul_pos (hpos w _ hσ) h1) (hb' w 0)
    calc Real.log (⨆ l, w.norm (σ l)) ≤ Real.log (w.bound N / w.norm (β (c w)) ^ m) :=
          Real.log_le_log (hsup w) hle
      _ = _ := by rw [Real.log_div hB0.ne' h1.ne', Real.log_pow]; ring
  have hS : (fun w : IndexSet F => Real.log (⨆ l, w.norm (σ l))).support.Finite := by
    refine (Set.Finite.biUnion (Set.toFinite {l | σ l ≠ 0}) fun l hl => (hNormAux _ hl).1).subset ?_
    intro w hw
    by_contra h
    simp only [Set.mem_iUnion, not_exists] at h
    replace h : ∀ l, σ l ≠ 0 → w.norm (σ l) = 1 := fun l hl => not_not.1 (h l hl)
    have h1 : ∀ l, w.norm (σ l) ≤ 1 := fun l => by
      by_cases hl : σ l = 0
      · rw [(hmul w (σ l) 1).2.2.2.1.2 hl]; exact zero_le_one
      · exact (h l hl).le
    have : (⨆ l, w.norm (σ l)) = 1 :=
      le_antisymm (ciSup_le h1) ((h 0 hσ).symm.le.trans (le_ciSup (Set.finite_range fun l => w.norm (σ l)).bddAbove 0))
    exact hw (by simp [this])
  have hFinSumUpper := finsum_le_finsum hS ((hB.union hNegLogSupportFin).subset (Function.support_add _ _)) hLogSupLe
  rw [finsum_add_distrib hB hNegLogSupportFin, hsum, ← mul_finsum] at hFinSumUpper
  rw [hHeight (Fin (n + 1)) σ fun h => hσ (congrFun h 0), finsum_neg_distrib]
  constructor
  · rw [finsum_neg_distrib] at hFinSumUpper
    linarith
  · linarith

end ArithmeticCore.Complete2.ParameterHeightAssembly
