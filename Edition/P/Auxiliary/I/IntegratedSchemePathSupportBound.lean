/- Reading edition
Uses monotonicity and integrability of logarithmic class word counts to bound integrated
scheme slice support by weighted path costs plus a column cardinality term.
-/

module

public import P.Auxiliary.S.SchemeSliceCoordinateSupportBounds

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : Scheme2 BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

theorem log_class_word_count_nonneg (Y : CoordIndex BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    0 ≤ logClassWordCount Y I j := Real.log_natCast_nonneg _

theorem log_class_word_count_antitone {Y Y' : CoordIndex BinaryIndex} (h : Y ≤ Y') : logClassWordCount Y' I j ≤
    logClassWordCount Y I j := by
  classical
  have hf : Function.FactorsThrough (CMFieldProperties2.component2 Y' : CMFieldProperties2 I j →
      _) (CMFieldProperties2.component2 Y) := fun _ _ => CMFieldProperties2.class_word_eq_of_le h
  refine log_natCast_mono (card_le_card_of_surjOn (Function.extend (CMFieldProperties2.component2 Y)
      (CMFieldProperties2.component2 Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrableOn_log_class_word_count {x : PartitionPath BinaryIndex} (hx : x.Adapted2 I) (j : ℕ) :
    IntegrableOn (fun t => logClassWordCount (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logClassWordCount (x t) I j := fun _ _ h => log_class_word_count_antitone (hx.mono h)
  have h1 : IntegrableOn (fun t => logClassWordCount (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), log_class_word_count_top]

theorem scaled_path_log_count_eq_integral (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    scaledPathLogCount x I j = (∫ t in Set.Ioi (0 : ℝ), logClassWordCount (x (t * (dyadicScale j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => logClassWordCount (x t) I j) 0 (inv_pos.2 (dyadic_scale_pos j)),
      scaledPathLogCount, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem support_integral_le_path_cost_sum (hx : ∀ c, (s.x c).Adapted2 I) {M : ℝ} (hMNonneg5 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : typeModel s I E j n τ ≠ 0) : layerIntegral (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) ≤
      ∑ c, colCount τ c * scaledPathLogCount (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := dyadic_scale_pos j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * dyadicScale j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => colCount τ c * logClassWordCount (s.x c (t * (dyadicScale j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have hBIntegrableOn (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => logClassWordCount (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrableOn_log_class_word_count (hx c) j)
    exact this.const_mul _
  have hSumBNonneg (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (log_class_word_count_nonneg ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * dyadicScale j then logFiberCard (typeModel s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => hBIntegrableOn c)) ?_
    · split_ifs
      exacts [log_support_card_nonneg .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (hSumBNonneg t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * dyadicScale j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (path_log_support_card_le hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (log_class_word_count_antitone ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (hSumBNonneg t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * dyadicScale j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg hMNonneg5 hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, colCount τ c * scaledPathLogCount (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, scaled_path_log_count_eq_integral]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => hBIntegrableOn c), integral_finsetSum _ fun c _ => hBIntegrableOn c,
    hA, hB] at hle
  rw [layerIntegral]
  nlinarith [mul_le_mul_of_nonneg_left (variance_le_two j) (mul_nonneg hMNonneg5 hκ)]

end AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
