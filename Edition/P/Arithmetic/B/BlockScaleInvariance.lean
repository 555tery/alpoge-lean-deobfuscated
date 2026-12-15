/- Reading edition
Proves invariance of block log-heights, defect place log-sums, weighted derivative
determinants, stage hypotheses, and exceptional loci under nonzero blockwise scaling,
establishing the system scaling reduction.
-/

import P.Arithmetic.F.FrameReductionForTangentHeights
import P.Vojta.B.BlockScalingAndNormalization

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open HeightFunctions NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations V.CenteredGaussianCombinations.BlockScaling

namespace BlockScaleReduction

theorem log_abs_discr_nonneg33 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem defect_log_sum_nonneg {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ blockRadical β Λ x := by
  unfold blockRadical
  refine finsum_nonneg fun w => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem defect_log_sum_block_scale {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) {c : B → F}
    (hc : ∀ b, c b ≠ 0) : blockRadical β Λ (fun l => c (β l) * x l) = blockRadical β Λ x := by
  have key : ∀ (w : FinitePlace F) (l l' : ι), β l' = β l →
      (w (c (β l) * x l) < w (c (β l') * x l') ↔ w (x l) < w (x l')) := by
    intro w l l' h
    rw [h, map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left (FinitePlace.pos_iff.mpr (hc _))
  classical
  unfold blockRadical
  refine finsum_congr fun w => if_congr ?_ rfl rfl
  exact exists_congr fun l => and_congr_right fun _ => exists_congr fun l' => and_congr_right fun h => key w l l' h

theorem block_log_height_block_scale (S : System) {F : Type} [Field F] [NumberField F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (b : S.B) : blockLogHeight S.β (fun l => c (S.β l) * x l) b = blockLogHeight S.β x b := by
  simp only [blockLogHeight]
  rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
    funext fun l => by simp [l.2]]
  exact logHeight_smul_eq_logHeight _ (hc b)

theorem log_deriv_det_block_scale (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) {I J : S.σ → S.σ ⊕ S.ν}
    (hI : S.β ∘ I = S.β ∘ Sum.inl) (hIndexJ : S.β ∘ J = S.β ∘ Sum.inl) :
    weightedMinor Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) I J =
      weightedMinor Λ x v I J := by
  have hDetAux4 : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)).det =
      (Matrix.of fun s t => v s (I t)).det := by
    have hM : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)) =
        Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I t)) *
          Matrix.diagonal (fun t => c (S.β (.inl t))) := by
      ext s t
      have hLimitAux : S.β (I t) = S.β (.inl t) := congrFun hI t
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hLimitAux]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp [hc]
  simp only [weightedMinor]
  rw [hDetAux4]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · have hLimitAux : S.β (I t) = S.β (.inl t) := congrFun hI t
    have hJt : S.β (J t) = S.β (.inl t) := congrFun hIndexJ t
    rw [hLimitAux, hJt, mul_div_mul_left _ _ (hc _)]
  · rfl

theorem det_log_height_block_scale (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] {c : S.B → F}
    (hc : ∀ b, c b ≠ 0) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) :
    weightedMinorHeight2 S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
      weightedMinorHeight2 S Λ x v := by
  unfold weightedMinorHeight2
  congr 1
  funext p
  exact log_deriv_det_block_scale S Λ hc x v p.2.1 p.2.2

theorem stage_hypotheses_block_scale (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.satisfiesStageHypotheses x v) :
    S.satisfiesStageHypotheses (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
  choose k hk using S.homogeneous
  have hPderivScale : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (blockPowerProduct c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_block_scale (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [aeval_block_smul_of_weighted_homogeneous (hk i), h1, mul_zero]
  · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
        Matrix.diagonal (fun i => blockPowerProduct c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
          Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hPderivScale]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => block_power_product_ne_zero hc _) h2)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
  · beta_reduce
    rw [h3]
    split_ifs with h
    · subst h
      simp [hc]
    · simp
  · beta_reduce
    have hTermScale : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
        ((c (S.β (.inl s)))⁻¹ * blockPowerProduct c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
      rw [hPderivScale]
      have := hc (S.β l)
      field_simp
    rw [Finset.sum_congr rfl fun l _ => hTermScale l, ← Finset.mul_sum, h4, mul_zero]

theorem exceptional_of_block_scale (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {e e' : ℕ}
    (he : e ≤ e') {x : S.σ ⊕ S.ν → F} (h : S.Exceptional2 e (fun l => c (S.β l) * x l)) : S.Exceptional2 e' x := by
  obtain ⟨H, hHNonneg, hHs, hEstimate11⟩ := h
  refine ⟨H, hHNonneg, small_mono8 he hHs, ?_⟩
  obtain ⟨hHsLeft, hHsRight⟩ := hHs.1
  have hs := aeval_block_smul_of_weighted_homogeneous (β := S.β ∘ Sum.inl) hHsRight c (x ∘ Sum.inl)
  have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = blockPowerProduct c hHsLeft * aeval (x ∘ Sum.inl) H := hs
  rw [hEstimate11] at hs'
  exact (mul_eq_zero.mp hs'.symm).resolve_left (block_power_product_ne_zero hc _)

end BlockScaleReduction

open BlockScaleReduction

theorem block_scale_reduction_holds : BlockScaleReduction := by
  intro S Λ 𝒟 a b ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ _ _ _ => Or.inr ?_⟩
    have : Subsingleton {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) //
        S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} :=
      ⟨fun p q => Subtype.ext (Prod.ext (funext fun s => (hσ.false s).elim) (funext fun s => (hσ.false s).elim))⟩
    rw [weightedMinorHeight2, logHeight_eq_zero_of_subsingleton]
    have h1 := defect_log_sum_nonneg S.β Λ x
    have h2 : 0 ≤ (a : ℝ) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) (log_abs_discr_nonneg33 F)
    have h3 : 0 ≤ ε * ∑ k, blockLogHeight S.β x k := mul_nonneg hε.le (Finset.sum_nonneg fun k _ => logHeight_nonneg _)
    have h4 : 0 ≤ ∑ s, blockLogHeight S.β x (S.β (.inl s)) := Finset.sum_nonneg fun s _ => logHeight_nonneg _
    simp only [zero_mul, add_zero]
    linarith
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ k, ∃ s, (∃ t, S.β (.inl t) = k) → S.β (.inl s) = k := fun k => by
    by_cases h : ∃ t, S.β (.inl t) = k
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.IsCompatibleLead lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hd hΛ hx _ => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, small_X3 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun k => (x (.inl (lead k)))⁻¹ with hcEq8
  have hc : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (hz _)
  have hLeadScaled : S.isNormalized lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, hcEq8]
    exact inv_mul_cancel₀ (hz _)
  have hLambdaBound : ∀ l ∈ Λ, c (S.β l) * x l ≠ 0 := fun l hl => mul_ne_zero (hc _) (hΛ l hl)
  rcases hB F _ _ hd hLambdaBound (stage_hypotheses_block_scale S hc hx) hLeadScaled with hE | hle
  · exact Or.inl (exceptional_of_block_scale S hc (le_max_left e 1) hE)
  · right
    simp only [det_log_height_block_scale S Λ hc x v, block_log_height_block_scale S hc x, defect_log_sum_block_scale S.β Λ x hc] at hle
    exact hle

end ArithmeticCore.WeightedCopyFamily
