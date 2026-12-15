/- Reading edition
Defines approximation forms attached to α and proves they are linearly independent with
controlled height. The product of their values at rounded vectors equals |q| times the
distances of qσ(αᵢ) to nearest integers.
-/

module
public import P.Roth.S.SimultaneousApproximationStatements
public import P.Roth.C.CoordinateFormReplacementBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finite_norm_cons_one_finite_support {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (one_le_finiteNorm_cons_one v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem form_height_le_of_norm_le {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      infiniteNorm2 w (Fin.cons 1 l : Fin (m + 1) → F) ≤ infiniteNorm2 w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      finiteNorm2 v (Fin.cons 1 l : Fin (m + 1) → F) ≤ finiteNorm2 v (Fin.cons 1 α : Fin (k + 1) → F)) :
    formHeight2 l ≤ formHeight2 α := by
  have hR : relativeMultiplicativeHeight (Fin.cons 1 l : Fin (m + 1) → F) ≤ relativeMultiplicativeHeight (Fin.cons 1 α :
      Fin (k + 1) → F) := by
    unfold relativeMultiplicativeHeight
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (one_le_infiniteNorm_cons_one w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (one_le_infiniteNorm_cons_one w l)) (hI w) _)
    · exact finprod_le_finprod₀ (finite_norm_cons_one_finite_support l)
        (fun v => zero_le_one.trans (one_le_finiteNorm_cons_one v l))
        (finite_norm_cons_one_finite_support α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (one_le_finiteNorm_cons_one v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (one_le_infiniteNorm_cons_one w α)) _
  unfold formHeight2 absoluteLogProjectiveHeight
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (one_le_relativeLogHeight_cons_one l)) hR) (Nat.cast_nonneg _)

theorem iSup_cons_approx_row_le (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (approximationForms α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have hBase4 : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using hBase4
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [approximationForms])
    · by_cases hj : j = i
      · subst hj
        simpa [approximationForms] using hm.trans hBase4
      · simpa [approximationForms, Pi.single_apply, hj] using h0.trans hBase4

theorem nonneg_hom_neg_one_le {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem form_height_approx_row_le {n : ℕ} (α : Fin n → F) (i : Fin n) :
    formHeight2 (approximationForms α i.succ) ≤ formHeight2 α := by
  refine form_height_le_of_norm_le _ _ (fun w => ?_) (fun v => ?_)
  · exact iSup_cons_approx_row_le (fun y => w y) (by simp) (nonneg_hom_neg_one_le w) (by simp) α i
  · exact iSup_cons_approx_row_le (fun y => v y) (by simp) (nonneg_hom_neg_one_le v) (by simp) α i

theorem list_height_approx_forms_le {n : ℕ} (α : Fin n → F) : listHeight2 (approximationForms α) ≤ formHeight2 α := by
  unfold listHeight2
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : approximationForms α 0 = Pi.single 0 1 := by simp [approximationForms]
    rw [h0, formHeight_single_one]
    exact form_height_nonneg α
  · exact form_height_approx_row_le α i

theorem approx_forms_height_le {n : ℕ} (α : Fin n → F) : formsComplexity (approximationForms α) ≤ formHeightWithDiscriminant α := by
  unfold formsComplexity formHeightWithDiscriminant
  linarith [list_height_approx_forms_le α]

theorem approx_forms_linear_independent {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => approximationForms α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * approximationForms α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [approximationForms, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [approximationForms, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem approx_form_zero_eval (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (approximationForms α 0 j) * (roundedApproximationVector σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [approximationForms, roundedApproximationVector]

theorem approx_form_succ_eval (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (approximationForms α i.succ j) * (roundedApproximationVector σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (approximationForms α i.succ j.succ) *
      (roundedApproximationVector σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [approximationForms, roundedApproximationVector]
    · intro j _ hj
      simp [approximationForms, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [approximationForms, roundedApproximationVector, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem approx_forms_norm_prod (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (approximationForms α (id i) j) *
        (roundedApproximationVector σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, distanceToNearestInteger (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [approx_form_zero_eval, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [approx_form_succ_eval, Complex.norm_real, Real.norm_eq_abs, distanceToNearestInteger]

theorem approximation_form_product : ApproximationFormProductStatement := fun _ _ _ _ α σ q =>
  ⟨approx_forms_linear_independent α, approx_forms_height_le α, approx_forms_norm_prod σ α q⟩

end ArithmeticCore.Roth2.Subspace2
