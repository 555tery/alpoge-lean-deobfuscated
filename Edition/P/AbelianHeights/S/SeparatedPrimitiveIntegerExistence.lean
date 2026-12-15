/- Reading edition
Constructs well-separated conjugate-symmetric target values at all complex embeddings of a
bounded-degree number field to prove the existence of a primitive algebraic integer with
controlled embedding sizes, pairwise conjugate separations, and bounded logarithmic
height.
-/

module
public import P.AbelianHeights.N.NumberFieldGeneratorHeightHypotheses
public import P.Roth.I.IntegralApproximationAtInfinitePlaces

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open ArithmeticCore.Roth2.Subspace2 (integralApproximationDegreeFactor archimedean_integer_approximation)

variable {L : Type} [Field L] [NumberField L]

private def infinitePlaceIndex (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def placeTarget (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((infinitePlaceIndex w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def embeddingTarget (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then placeTarget R (mk φ) else conj (placeTarget R (mk φ))

private lemma place_idx_add_one_le_finrank (w : InfinitePlace L) :
    (infinitePlaceIndex w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : infinitePlaceIndex w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma place_target_re (R : ℝ) (w : InfinitePlace L) :
    (placeTarget R w).re = R * infinitePlaceIndex w := by
  unfold placeTarget
  split_ifs <;> simp

private lemma place_target_im_of_is_real (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (placeTarget R w).im = 0 := by
  unfold placeTarget
  simp [hw]

private lemma place_target_im_of_not_is_real (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (placeTarget R w).im = R := by
  unfold placeTarget
  simp [hw]

open Classical in
private lemma norm_place_target_le {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖placeTarget R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(infinitePlaceIndex w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (infinitePlaceIndex w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold placeTarget
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (place_idx_add_one_le_finrank w)) hR

private lemma embedding_target_re (R : ℝ) (φ : L →+* ℂ) :
    (embeddingTarget R φ).re = R * infinitePlaceIndex (mk φ) := by
  unfold embeddingTarget
  split_ifs <;> simp [place_target_re]

private lemma norm_embedding_target_le {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖embeddingTarget R φ‖ ≤ R * finrank ℚ L := by
  unfold embeddingTarget
  split_ifs
  · exact norm_place_target_le hR _
  · rw [Complex.norm_conj]
    exact norm_place_target_le hR _

private lemma norm_embedding_target_sub_le {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖placeTarget R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖embeddingTarget R φ - φ a‖ ≤ ρ := by
  unfold embeddingTarget
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have hConj : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [hConj, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma le_norm_sub_conj_of_im_eq {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma one_le_abs_nat_cast_sub {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma embedding_target_separation {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖embeddingTarget R φ - embeddingTarget R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have hEmb := place_target_im_of_not_is_real R hnr
    unfold embeddingTarget
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · simp only [he, hφψ, ↓reduceIte]
      exact le_norm_sub_conj_of_im_eq hR hEmb
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have hNonzero : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact le_norm_sub_conj_of_im_eq hR hEmb
  · have hk : infinitePlaceIndex (mk φ) ≠ infinitePlaceIndex (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have hReDiff : (embeddingTarget R φ - embeddingTarget R ψ).re =
        R * ((infinitePlaceIndex (mk φ) : ℝ) - infinitePlaceIndex (mk ψ)) := by
      rw [Complex.sub_re, embedding_target_re, embedding_target_re]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(infinitePlaceIndex (mk φ) : ℝ) - infinitePlaceIndex (mk ψ)| :=
        mul_le_mul_of_nonneg_left (one_le_abs_nat_cast_sub hk) hR
      _ = |(embeddingTarget R φ - embeddingTarget R ψ).re| := by
        rw [hReDiff, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem exists_separated_primitive_integer : separatedGeneratorAtScale := by
  intro d
  refine ⟨(integralApproximationDegreeFactor d : ℝ) + d + 3, ?_⟩
  intro L _ _ hL H hH
  set C : ℝ := (integralApproximationDegreeFactor d : ℝ) + d + 3 with hCDef15
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ d := by exact_mod_cast hL
  have hcov : (integralApproximationDegreeFactor n : ℝ) ≤ integralApproximationDegreeFactor d := by
    unfold integralApproximationDegreeFactor
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have hConstSq : (0 : ℝ) ≤ integralApproximationDegreeFactor d := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCNonneg : 3 ≤ C := by rw [hCDef15]; linarith
  have hsplit : C * (x + 1) = (integralApproximationDegreeFactor d : ℝ) * (x + 1) + (d + 3) * (x + 1) := by
    rw [hCDef15]; ring
  have h3 : (3 : ℝ) ≤ (d + 3) * (x + 1) := by nlinarith
  have hcx : (integralApproximationDegreeFactor n : ℝ) * (1 + x) ≤
      (integralApproximationDegreeFactor d : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have hThreeLeH : 3 ≤ H := by
    have := mul_nonneg hConstSq (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have hRNonneg : 0 ≤ R := (Real.exp_pos H).le
  have hHalfRPos : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := archimedean_integer_approximation n L rfl
    (placeTarget R) (fun w hw => place_target_im_of_is_real R hw)
  set ρ := Real.exp ((integralApproximationDegreeFactor n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have hLogFourLeThree : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hFourRhoEq : 4 * ρ = Real.exp (Real.log 4 + (integralApproximationDegreeFactor n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [hFourRhoEq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hApProperty := norm_embedding_target_sub_le hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := embedding_target_separation hRNonneg h
    have h2 := hApProperty φ
    have h3 := hApProperty ψ
    have e : embeddingTarget R φ - embeddingTarget R ψ =
        (embeddingTarget R φ - φ a) - (embeddingTarget R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((embeddingTarget R φ - φ a) - (embeddingTarget R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (embeddingTarget R φ - φ a) (embeddingTarget R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := norm_embedding_target_le hRNonneg φ
    have h2 := hApProperty φ
    have h3 : ‖φ a‖ ≤ ‖embeddingTarget R φ‖ + ‖embeddingTarget R φ - φ a‖ := by
      have := norm_sub_le (embeddingTarget R φ) (embeddingTarget R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (d : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * d := mul_le_mul_of_nonneg_left hnd hRNonneg
    have h6 : R * (d + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 hRNonneg
    rw [Real.exp_add]
    linarith
  have hLogNormLe : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have hLogHeightLe : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have hValNonneg : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg hValNonneg]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact hLogNormLe _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra hNonzero
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => hNonzero (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => hLogNormLe φ, fun φ ψ h => ?_, hLogHeightLe⟩
  have h := hsep φ ψ h
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log hHalfRPos h

end ArithmeticCore.AbelianHeights2
