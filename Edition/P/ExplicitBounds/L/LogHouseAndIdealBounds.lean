/- Reading edition
Establishes bounds relating integer logarithmic height, algebraic integer house, field
norm and height, and finds a nonzero ideal element satisfying prescribed archimedean
bounds.
-/

import P.ExplicitBounds.P.PeriodTransferConditions
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.ExplicitBounds.F.FractionHeightByIdealNorms
import P.ExplicitBounds.I.IdealElementWithPrescribedPlaceBounds

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open NumberField Module _root_.StatementData

theorem integer_log_height_nonneg (n : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight n := Real.log_nonneg (le_max_left _ _)

theorem abs_le_exp_integer_log_height (n : ℤ) : |(n : ℝ)| ≤ Real.exp (ArithmeticCore.integerLogHeight n) := by
  rw [ArithmeticCore.integerLogHeight, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem integer_log_height_mono_of_abs_le {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : ArithmeticCore.integerLogHeight m ≤
    ArithmeticCore.integerLogHeight n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem integer_log_height_le_log_of_abs_le {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) :
    ArithmeticCore.integerLogHeight n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem integer_log_height_le_of_abs_le_exp {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    ArithmeticCore.integerLogHeight n ≤ E := by
  simpa using integer_log_height_le_log_of_abs_le (Real.one_le_exp hE) h

theorem integer_log_height_mul_le3 (m n : ℤ) : ArithmeticCore.integerLogHeight (m * n) ≤
    ArithmeticCore.integerLogHeight m + ArithmeticCore.integerLogHeight n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [ArithmeticCore.integerLogHeight, ArithmeticCore.integerLogHeight, ArithmeticCore.integerLogHeight,
      ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem integer_log_height_nat_cast_of_one_le {w : ℕ} (hw : 1 ≤ w) : ArithmeticCore.integerLogHeight (w : ℤ) = Real.log w := by
  rw [ArithmeticCore.integerLogHeight, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem one_le_log_discr_bound : 1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem log_house_nonneg4 (x : 𝓞 F) : 0 ≤ ArithmeticCore.HeightElimination.logHouse x := Real.log_nonneg (le_max_left _ _)

theorem log_house_zero : ArithmeticCore.HeightElimination.logHouse (0 : 𝓞 F) = 0 := by
  simpa [ArithmeticCore.integerLogHeight] using ArithBounds.NumberFieldReduction2.logHouse_intCast (F := F) 0

private theorem infinite_place_le_exp_log_house (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (ArithmeticCore.HeightElimination.logHouse x) := by
  rw [ArithmeticCore.HeightElimination.logHouse, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem ht_le_log_house (x : 𝓞 F) : ht (x : F) ≤ ArithmeticCore.HeightElimination.logHouse x := by
  have h := ArithBounds.NumberFieldReduction2.fraction_height_identity F x 1 one_ne_zero
  have hSpanTop : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [hSpanTop, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    ArithBounds.NumberFieldReduction2.logNorm2, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * ArithmeticCore.HeightElimination.logHouse x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (log_house_nonneg4 x)) (infinite_place_le_exp_log_house x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem integer_log_height_norm_eq_log_abs_norm {x : 𝓞 F} (hx : x ≠ 0) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = ArithBounds.NumberFieldReduction2.logNorm2 x :=
  ArithBounds.NumberFieldReduction2.integerLogHeight_eq_log_abs _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem integer_log_height_norm_le_finrank_mul_house (x : 𝓞 F) : ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) ≤
    finrank ℚ F * ArithmeticCore.HeightElimination.logHouse x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ArithmeticCore.integerLogHeight, log_house_zero]
  · exact integer_log_height_norm_eq_log_abs_norm hx ▸ (ArithBounds.NumberFieldReduction2.logAbsNorm_bounds x hx).2

theorem integer_log_height_norm_eq_sum_log (x : 𝓞 F) (hx : x ≠ 0) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [integer_log_height_norm_eq_log_abs_norm hx, ArithBounds.NumberFieldReduction2.sum_log_infinitePlace_eq_logAbsNorm x hx]

theorem log_house_le_iff_forall_infinite_place_le (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    ArithmeticCore.HeightElimination.logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (infinite_place_le_exp_log_house x w).trans (Real.exp_le_exp.2 h),
    ArithBounds.NumberFieldReduction2.logHouse_le_of_infinitePlace_le x hL⟩

theorem log_house_int_smul_le (n : ℤ) (x : 𝓞 F) : ArithmeticCore.HeightElimination.logHouse (n • x) ≤
    ArithmeticCore.integerLogHeight n + ArithmeticCore.HeightElimination.logHouse x := by
  rw [zsmul_eq_mul, ← ArithBounds.NumberFieldReduction2.logHouse_intCast (F := F)]
  exact ArithBounds.NumberFieldReduction2.logHouse_mul_le _ _

theorem log_house_le_log_house_nat_cast_mul {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    ArithmeticCore.HeightElimination.logHouse x ≤ ArithmeticCore.HeightElimination.logHouse ((w : 𝓞 F) * x) := by
  rw [ArithmeticCore.HeightElimination.logHouse, ArithmeticCore.HeightElimination.logHouse]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem log_house_sum_le_add_card {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ArithmeticCore.HeightElimination.logHouse (g i) ≤ B) : ArithmeticCore.HeightElimination.logHouse (∑ i ∈
        s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (ArithmeticCore.HeightElimination.logHouse (g a)) (ArithmeticCore.HeightElimination.logHouse (∑ i ∈ s,
        g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [ArithBounds.NumberFieldReduction2.logHouse_add_le (g a) (∑ i ∈ s, g i)]

theorem exists_ideal_element_with_place_bounds (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) * t w :=
  ArithBounds.NumberFieldReduction2.exists_ideal_element_place_bounds I hI t ht hN

def LogHouseProperties : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧ ∀ x y : 𝓞 F,
  ArithmeticCore.HeightElimination.logHouse (x * y) ≤ ArithmeticCore.HeightElimination.logHouse x +
      ArithmeticCore.HeightElimination.logHouse y ∧
  ArithmeticCore.HeightElimination.logHouse (x + y) ≤ max (ArithmeticCore.HeightElimination.logHouse x)
      (ArithmeticCore.HeightElimination.logHouse y) + 1 ∧ ArithmeticCore.HeightElimination.logHouse (-x) =
      ArithmeticCore.HeightElimination.logHouse x ∧
  0 ≤ ArithmeticCore.HeightElimination.logHouse x ∧
  (y ≠ 0 → ArithmeticCore.HeightElimination.logHouse x ≤ ArithmeticCore.HeightElimination.logHouse (x * y) +
      ((finrank ℚ F : ℝ) - 1) * ArithmeticCore.HeightElimination.logHouse y) ∧
  ht (x : F) ≤ ArithmeticCore.HeightElimination.logHouse x ∧ ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) ≤
      finrank ℚ F * ArithmeticCore.HeightElimination.logHouse x ∧
  (x ≠ 0 → ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (ArithmeticCore.HeightElimination.logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, ArithmeticCore.HeightElimination.logHouse (n : 𝓞 F) = ArithmeticCore.integerLogHeight n

theorem log_house_properties : LogHouseProperties := fun _ _ _ =>
  ⟨one_le_log_discr_bound, fun x y => ⟨ArithBounds.NumberFieldReduction2.logHouse_mul_le x y,
      ArithBounds.NumberFieldReduction2.logHouse_add_le x y,
    ArithBounds.NumberFieldReduction2.logHouse_neg x, log_house_nonneg4 x,
        ArithBounds.NumberFieldReduction2.logHouse_le_of_mul x y, ht_le_log_house x,
    integer_log_height_norm_le_finrank_mul_house x, integer_log_height_norm_eq_sum_log x, fun _ hL =>
        log_house_le_iff_forall_infinite_place_le x hL, ArithBounds.NumberFieldReduction2.logHouse_intCast⟩⟩

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
