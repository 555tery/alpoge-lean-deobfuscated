/- Reading edition
Combines comparisons of finite log norms and archimedean square norms under a field
extension to bound the base-changed relative height below by the degree times the original
height.
-/

module
public import P.AbelianHeights.H.HeightBaseChangeAndDiscriminants

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

private lemma ereal_coe_finset_sum2 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma neg_add_le_scaled_neg {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
    (h : y ≤ (n : EReal) * x) :
    (n : EReal) * -(x + (a : EReal)) ≤ -(y + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [EReal.coe_zero, zero_mul] at h ⊢
    simpa using EReal.neg_le_neg_iff.2 h
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, le_bot_iff] at h
    rw [h, EReal.bot_add, EReal.neg_bot]
    exact le_top
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn]
    exact bot_le
  | coe x =>
    induction y using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.neg_bot]; exact le_top
    | top =>
      rw [← EReal.coe_mul] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      nlinarith

variable {g : ℕ}

private lemma arch_log_sum_eq_real {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : ImportedTopFormModel K E g) (hm : m.Regular2) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archSqNorm2 s).toReal : ℝ) : EReal) := by
  rw [ereal_coe_finset_sum2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma regular_of_arch_sq_norm_eq {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : ImportedTopFormModel K E g)
    (m' : ImportedTopFormModel L E' g) (hm : m.Regular2)
    (hArchCompat : ∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))) :
    m'.Regular2 := fun s => by
  rw [hArchCompat]
  exact hm _

private lemma finrank_mul_relHeight_le_baseChange {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : sumEmbeddingsBaseChange) (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g)
    (hm : m.Regular2)
    (hArchCompat : ∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L)))
    (hF : m'.finLogNormSum2 ≤ ((finrank K L : ℝ) : EReal) * m.finLogNormSum2) :
    ((finrank K L : ℝ) : EReal) * m.relFaltingsHeight2 ≤ m'.relFaltingsHeight2 := by
  have hm' := regular_of_arch_sq_norm_eq m m' hm hArchCompat
  unfold ImportedTopFormModel.relFaltingsHeight2
  rw [arch_log_sum_eq_real m hm, arch_log_sum_eq_real m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.archSqNorm2 s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archSqNorm2 s).toReal := by
    simp_rw [hArchCompat]
    exact hsum K L fun t => 1 / 2 * Real.log (m.archSqNorm2 t).toReal
  rw [hA]
  exact neg_add_le_scaled_neg (Nat.cast_nonneg _) _ hF

public theorem rel_height_base_change_of_parts : relHeightBaseChangeOfParts := by
  intro hImported hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', hCoord, hcoeff, hArchCompat⟩ := hImported g K L E E' φ hφ m
  have hm' := regular_of_arch_sq_norm_eq m m' hm hArchCompat
  exact ⟨m', hm', finrank_mul_relHeight_le_baseChange hsum m m' hm hArchCompat
    (hfin g K L E E' φ hφ hE m m' hm hm' hCoord hcoeff)⟩

end ArithmeticCore.AbelianHeights2
