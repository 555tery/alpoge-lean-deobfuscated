/- Reading edition
Defines a uniform negative local logarithm bound and derives it after eight growth jumps
from auxiliary parameter estimates and effective prime selection.
-/

module
public import P.Arithmetic.N.NormHeightBoundAssembly
public import P.Arithmetic.W.WittGluingLocalLogEstimate

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.HeightElimination (onePlusLogAbsDiscriminant)

def NegativeLocalLogSumBound (G : ℕ → ℕ) : Prop :=
  Good G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded2 s q) → WittGluingCondition (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), onePlusLogAbsDiscriminant F ≤ J / G s →
        VanishesOnIdeal3 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        negativeLocalLogSum (fun f => t (β f)) a b < J / s

theorem witt_gluing_condition_mono {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : WittGluingCondition I z β k) : WittGluingCondition I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem local_log_sum_bound_of_lift (additionLawsExistIff : GrowthClosureProperties) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : Good G')
    (h : IsWittGluingLogBound G) : NegativeLocalLogSumBound G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD hPos12 hz hβ hBeta hfin hinf
  have hPowBound8 : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 hPowBound8).trans (((additionLawsExistIff G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have hleReal : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((additionLawsExistIff G' hG').1 s))
  have hLD : 1 ≤ onePlusLogAbsDiscriminant F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold onePlusLogAbsDiscriminant
    linarith
  have hq : 0 < J / G' s := by linarith
  have hIndexJ : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have hsAux2 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right hleReal hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos hsAux2 hIndexJ]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (witt_gluing_condition_mono (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => hPos12 q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨hBeta f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ hsAux2]
  push_cast at key
  nlinarith

theorem NegativeLocalLogSumBound.to_projective_filtration_bound {G : ℕ → ℕ} (h : NegativeLocalLogSumBound G) : ArithmeticCore.FrobeniusProjectiveFiltration.IsWittGluingLogBound G := h

theorem local_log_sum_bound_of_prime_selection (s : AuxiliaryParameterEstimates) {G : ℕ → ℕ} (hG : Good G) (hBase47 : EffectivePrimeSelectionBound G) :
    NegativeLocalLogSumBound (jump2^[8] G) :=
  local_log_sum_bound_of_lift s.additionLawsExistIff (iterated_lift_and_lift_jump_iterates s.additionLawsExistIff hG 7 0).2 (iterated_lift_and_lift_jump_iterates s.additionLawsExistIff hG 8 0).2.1
    (place_sum_bound_iterate s hG hBase47)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
