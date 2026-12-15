/- Reading edition
Expresses logarithmic numerator support as a sum over finite places and bounds selected
prime contributions using this support and positive logarithms of an auxiliary element.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Module IsDedekindDomain

namespace Vojta

variable {F : Type} [Field F] [NumberField F]

theorem FinitePlaceExt.abs_le_inv_norm_of_lt_one (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  have hN : (1 : NNReal) < Ideal.absNorm w.maximalIdeal.asIdeal :=
    HeightOneSpectrum.one_lt_absNorm_nnreal _
  have hm : w.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  rw [← FinitePlace.norm_embedding_eq w, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hm] at h ⊢
  set k := (WithZero.unzero hm).toAdd
  have hk : k < 0 := by
    by_contra hk
    have : (1 : NNReal) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ k :=
      one_le_zpow₀ hN.le (not_lt.mp hk)
    exact absurd h (not_lt.mpr (by exact_mod_cast this))
  have hle : (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ k ≤
      (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hN.le (by omega)
  rw [zpow_neg_one] at hle
  exact_mod_cast hle

theorem FinitePlaceExt.log_norm_le_neg_log_of_lt_one (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x < 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w x) := by
  have hpos : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hl := Real.log_le_log hpos (FinitePlaceExt.abs_le_inv_norm_of_lt_one w hx h)
  rw [Real.log_inv] at hl
  linarith

theorem FinitePlaceExt.log_norm_le_log_of_one_lt (w : FinitePlace F) {x : F} (h : 1 < w x) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.log (w x) := by
  have hx : x ≠ 0 := fun h0 => by rw [h0, map_zero] at h; linarith
  have h' : w x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  have := FinitePlaceExt.log_norm_le_neg_log_of_lt_one w (inv_ne_zero hx) h'
  rwa [map_inv₀, Real.log_inv, neg_neg] at this

theorem FinitePlaceExt.finite_support_log_abs (x : F) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h1 => hw ?_
  simp [show w x = 1 from h1]

theorem FinitePlaceExt.finite_support_pos_log_abs (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h1 => hw ?_
  simp [show w x = 1 from h1]

theorem finite_support_diagonal {ι : Type} [Finite ι] (I : FinitePlace F → ι)
    (h : ι → FinitePlace F → ℝ) (hh : ∀ w₀, (Function.support (h (I w₀))).Finite) :
    (Function.support fun w => h (I w) w).Finite := by
  refine (Set.toFinite (Set.range I)).biUnion (t := fun i => Function.support (h i))
    (fun i hi => ?_) |>.subset ?_
  · obtain ⟨w₀, rfl⟩ := hi
    exact hh w₀
  · intro w hw
    exact Set.mem_biUnion (Set.mem_range_self w) hw

theorem finite_support_log_sup_abs {α : Type} (s : Finset α) (y : α → F) (hs : ∃ a ∈ s, y a ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (⨆ a : s, w (y a))).Finite := by
  classical
  obtain ⟨a₀, ha₀, hy₀⟩ := hs
  have : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (⋃ a ∈ s.filter (fun a => y a ≠ 0),
      Function.mulSupport fun w : FinitePlace F => w (y a)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun a ha =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp ha).2
  refine hfin.subset fun w hw => ?_
  by_contra hout
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have hBase4 : ∀ a ∈ s, y a ≠ 0 → w (y a) = 1 := fun a ha h0 =>
    hout a (Finset.mem_filter.mpr ⟨ha, h0⟩)
  apply hw
  have hle : ∀ a : s, w (y a) ≤ 1 := fun a => by
    by_cases h0 : y a = 0
    · simp [h0]
    · exact (hBase4 a a.2 h0).le
  have h1 : (⨆ a : s, w (y a)) = 1 :=
    le_antisymm (ciSup_le hle) (Finite.le_ciSup_of_le ⟨a₀, ha₀⟩ (hBase4 a₀ ha₀ hy₀).ge)
  simp [h1]

private theorem finite_place_pow_eq_apply_pow (v : HeightOneSpectrum (𝓞 F)) (c : F) (d : ℕ) :
    FinitePlace.mk v c ^ d = FinitePlace.mk v (c ^ d) := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, map_pow, norm_pow]

private theorem finite_place_lt_iff_valuation_lt3 (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

open Classical in
theorem log_numerator_support_eq_finsum {r : ℕ} (z : Fin (r + 1) → F) (t : F) (e : ℕ) :
    logCoordinateRadical z t e = ∑ᶠ w : FinitePlace F,
      if ∃ b, w t < w (z b) ^ e then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold logCoordinateRadical
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∃ b, (E w).valuation F t < (E w).valuation F (z b) ^ e) ↔
      ∃ b, w t < w (z b) ^ e := by
    refine exists_congr fun b => ?_
    rw [← map_pow, ← finite_place_lt_iff_valuation_lt3, ← finite_place_pow_eq_apply_pow, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem finite_support_numerator_summand {r : ℕ} (z : Fin (r + 1) → F) {t : F} (ht : t ≠ 0) (e : ℕ) :
    (Function.support fun w : FinitePlace F =>
      if ∃ b, w t < w (z b) ^ e then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      else 0).Finite := by
  have hy : ∀ b, {w : FinitePlace F | 1 < w (z b)}.Finite := by
    intro b
    by_cases hb : z b = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z b) := hw
      rw [hb, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hb).subset fun w hw => ne_of_gt hw
  refine ((FinitePlace.hasFiniteMulSupport ht).union (Set.finite_iUnion hy)).subset
    fun w hw => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists, not_lt, not_not] at hn
  apply hw
  dsimp only
  rw [ite_eq_right_iff]
  rintro ⟨b, hb⟩
  rw [hn.1] at hb
  exact absurd hb (pow_le_one₀ (by positivity) (hn.2 b)).not_gt

open Classical in
theorem log_norm_sum_le_support_add_pos_log {r : ℕ} (z : Fin (r + 1) → F) {t : F} (ht : t ≠ 0) (e : ℕ) (θ : F)
    (T : FinitePlace F → Prop) (hT : ∀ w, T w → w θ ≤ 1 → ∃ b, w t < w (z b) ^ e) :
    ∑ᶠ w : FinitePlace F, (if T w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      logCoordinateRadical z t e + ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
  have hLogNormBound : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have hInput5 := logNumeratorSupport_nonneg z t e
  have hLabelBound : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  by_cases hfin : (Function.support fun w : FinitePlace F =>
      if T w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite
  · rw [log_numerator_support_eq_finsum, ← finsum_add_distrib (finite_support_numerator_summand z ht e)
      (FinitePlaceExt.finite_support_pos_log_abs θ)]
    refine finsum_le_finsum hfin ((finite_support_numerator_summand z ht e).union
      (FinitePlaceExt.finite_support_pos_log_abs θ) |>.subset (Function.support_add _ _))
      fun w => ?_
    have hp : 0 ≤ Real.posLog (w θ) := Real.posLog_nonneg
    by_cases hw : T w
    · rw [ite_eq_left hw]
      rcases le_or_gt (w θ) 1 with h1 | h1
      · rw [ite_eq_left (hT w hw h1)]
        linarith
      · have := FinitePlaceExt.log_norm_le_log_of_one_lt w h1
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact h1.le)]
        split_ifs <;> linarith [hLogNormBound w]
    · rw [ite_eq_right hw]
      split_ifs <;> linarith [hLogNormBound w]
  · rw [finsum_of_infinite_support hfin]
    linarith

end Vojta

end ArithmeticResults.GeneratedCotangent2
