/- Reading edition
Combines local determinant estimates using the product formula, bounds finite place
corrections by coordinate heights and extracts an individual inequality from a summed
bound.
-/

module
public import P.AdditionalResults.P.PublicDependencyExport
public import P.Arithmetic.L.LogarithmicProductFormula
public import P.Arithmetic.B.BadFinitePlaceLogNormEstimate

@[expose] public section

noncomputable section
namespace ArithmeticResults.RelativeHeightBounds
open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace RelativeDeterminantAveraging

theorem coord_ne_zero_of_log_det_ne_zero {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : tangentLogMinor x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold tangentLogMinor
  exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]

variable {F : Type} [Field F] [NumberField F]

theorem log_norm_nonneg (w : FinitePlace F) : 0 ≤ importedCharts.logNorm2 w := Real.log_natCast_nonneg _

theorem finite_nonunit_places (y : F) : {w : FinitePlace F | y ≠ 0 ∧ w y ≠ 1}.Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => hw.2

section PrimitiveSumRadicalBound
variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def relativePrimePenalty (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) : ℝ :=
  if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (I s)) ≠ 1 then importedCharts.logNorm2 w else 0

def relativeDeterminantSum (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
    (b : FinitePlace F → σ → σ ⊕ ν) : ℝ :=
  ∑ w : InfinitePlace F, w.mult * Real.log (w (tangentLogMinor x v (a w))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (tangentLogMinor x v (b w))) - relativePrimePenalty z x (b w) w)

theorem relative_bound_iff_det_sum_le (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) :
    CorrectedPlaceLogSumBound z x v E ↔ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) → relativeDeterminantSum z x v a b ≤ E := Iff.rfl

theorem relative_prime_penalty_nonneg (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) :
    0 ≤ relativePrimePenalty z x I w := by
  unfold relativePrimePenalty
  split_ifs
  · exact log_norm_nonneg w
  · exact le_rfl

theorem relative_penalty_eq_log_norm {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hz : ∀ j, z j ≠ 0 → w (z j) = 1) {s : σ} (hs : w (x (I s)) ≠ 1) : relativePrimePenalty z x I w = importedCharts.logNorm2 w := by
  unfold relativePrimePenalty
  rw [if_pos ⟨hz, s, hs⟩]

theorem relative_penalty_eq_zero_of_units {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hx : ∀ s, w (x (I s)) = 1) : relativePrimePenalty z x I w = 0 := by
  unfold relativePrimePenalty
  rw [if_neg fun h => h.2.elim fun s hs => hs (hx s)]

open Classical in
def basePrimePenalty (z : Z → F) (w : FinitePlace F) : ℝ := if ∀ j, z j ≠ 0 → w (z j) = 1 then 0 else importedCharts.logNorm2 w

theorem base_penalty_eq_zero {z : Z → F} {w : FinitePlace F} (h : ∀ j, z j ≠ 0 → w (z j) = 1) : basePrimePenalty z w = 0 := by
  unfold basePrimePenalty
  rw [if_pos h]

theorem base_penalty_eq_log_norm {z : Z → F} {w : FinitePlace F} (h : ¬ ∀ j, z j ≠ 0 → w (z j) = 1) :
    basePrimePenalty z w = importedCharts.logNorm2 w := by
  unfold basePrimePenalty
  rw [if_neg h]

theorem base_penalty_nonneg (z : Z → F) (w : FinitePlace F) : 0 ≤ basePrimePenalty z w := by
  unfold basePrimePenalty
  split_ifs
  · exact le_rfl
  · exact log_norm_nonneg w

end PrimitiveSumRadicalBound

open Classical in
def chartPrimePenalty {B ι : Type} (u : B → ι → F) (I : B) (w : FinitePlace F) : ℝ :=
  if ∃ i, w (u I i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

theorem chart_sum_eq_sum_sub_penalty {B ι : Type} (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    placeLogSum j u a b = ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - chartPrimePenalty u (b w) w) := rfl

theorem chart_penalty_eq_log_norm {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ∃ i, w (u I i) ≠ 1) :
    chartPrimePenalty u I w = importedCharts.logNorm2 w := by
  unfold chartPrimePenalty
  rw [if_pos h]
  rfl

theorem chart_penalty_eq_zero {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ¬ ∃ i, w (u I i) ≠ 1) :
    chartPrimePenalty u I w = 0 := by
  unfold chartPrimePenalty
  rw [if_neg h]

theorem sum_le_finsum_of_nonneg {f : FinitePlace F → ℝ} (hf : Function.HasFiniteSupport f) (h0 : ∀ w, 0 ≤ f w)
    (s : Finset (FinitePlace F)) : ∑ w ∈ s, f w ≤ ∑ᶠ w, f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem base_penalty_le_sum_pos_log {Z : Type} [Fintype Z] (z : Z → F) (w : FinitePlace F) :
    basePrimePenalty z w ≤ ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) := by
  have h0 : ∀ j, 0 ≤ Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹) := fun j =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
  · rw [base_penalty_eq_zero hg]
    exact Finset.sum_nonneg fun j _ => h0 j
  · rw [base_penalty_eq_log_norm hg]
    push Not at hg
    obtain ⟨j, hj, hw⟩ := hg
    exact (ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds.badPlaceLogNormBound.log_norm_le_logPos_add_inv w hj hw).trans
      (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

theorem sum_base_penalty_le_twice_height {Z : Type} [Fintype Z] (z : Z → F) (s : Finset (FinitePlace F)) :
    ∑ w ∈ s, basePrimePenalty z w ≤ 2 * ∑ j, logHeight₁ (z j) := by
  calc ∑ w ∈ s, basePrimePenalty z w ≤ ∑ w ∈ s, ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) :=
        Finset.sum_le_sum fun w _ => base_penalty_le_sum_pos_log z w
    _ = ∑ j, (∑ w ∈ s, Real.posLog (w (z j)) + ∑ w ∈ s, Real.posLog (w (z j)⁻¹)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ ∑ j, (logHeight₁ (z j) + logHeight₁ (z j)) := Finset.sum_le_sum fun j _ => add_le_add
        ((sum_le_finsum_of_nonneg (ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds.badPlaceLogNormBound.finite_support_finite_place_log_pos (z j))
          (fun _ => Real.posLog_nonneg) s).trans (ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds.badPlaceLogNormBound.finsum_finite_log_pos_le_log_height_one (z j)))
        ((sum_le_finsum_of_nonneg (ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds.badPlaceLogNormBound.finite_support_finite_place_log_pos (z j)⁻¹)
          (fun _ => Real.posLog_nonneg) s).trans
            (ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds.badPlaceLogNormBound.finsum_finite_log_pos_inv_le_log_height_one (z j)))
    _ = 2 * ∑ j, logHeight₁ (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_local_bounds_by_product_formula {r : ℕ} {c : F} (hc : c ≠ 0) (s : Finset (FinitePlace F))
    (inf : Fin r → InfinitePlace F → ℝ) (localSum : InfinitePlace F → ℝ) (fin : Fin r → FinitePlace F → ℝ)
    (pred_forall_finite badLocus : FinitePlace F → ℝ) (B : ℝ) (hinf : ∀ v, ∑ i, inf i v = localSum v + v.mult * Real.log (v c))
    (hfin : ∀ w, ∑ i, fin i w ≤ pred_forall_finite w + Real.log (w c) + badLocus w)
    (hout : ∀ w ∉ s, (∀ i, fin i w = 0) ∧ pred_forall_finite w = 0 ∧ w c = 1) (hBadCard : ∑ w ∈ s, badLocus w ≤ B) :
    ∑ i, (∑ v, inf i v + ∑ᶠ w, fin i w) ≤ ∑ v, localSum v + ∑ᶠ w, pred_forall_finite w + B := by
  have hs : ∀ f : FinitePlace F → ℝ, (∀ w ∉ s, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ s, f w := fun f hf =>
    finsum_eq_sum_of_support_subset f fun w hw => by_contra fun h => hw (hf w h)
  have hpf := ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution.log_product_formula2 F c hc
  rw [hs (fun w => Real.log (w c)) fun w hw => by rw [(hout w hw).2.2, Real.log_one]] at hpf
  have h1 : ∑ i, ∑ᶠ w, fin i w = ∑ w ∈ s, ∑ i, fin i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hs (fin i) fun w hw => (hout w hw).1 i
  have h2 : ∑ i, ∑ v, inf i v = ∑ v, localSum v + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hinf v
  have h3 : ∑ w ∈ s, ∑ i, fin i w ≤ ∑ w ∈ s, (pred_forall_finite w + Real.log (w c) + badLocus w) :=
    Finset.sum_le_sum fun w _ => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Finset.sum_add_distrib, h1, h2, hs pred_forall_finite fun w hw => (hout w hw).2.1]
  linarith

section Product
variable {Z σ ν ι : Type} [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {r : ℕ} {z : Z → F} {U : Finset Z} {x : Fin r → σ ⊕ ν → F} {v : Fin r → σ → σ ⊕ ν → F} {X : ι → F}
  {V : U ⊕ Fin r × σ → ι → F} {Φ : (Fin r → σ → σ ⊕ ν) → U ⊕ Fin r × σ → ι}

theorem combined_log_det_ne_zero (hz : ∀ j ∈ U, z j ≠ 0)
    (hIndexJ : ∀ I, tangentLogMinor X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, tangentLogMinor (x i) (v i) (I i))
    {I : Fin r → σ → σ ⊕ ν} (hI : ∀ i, tangentLogMinor (x i) (v i) (I i) ≠ 0) : tangentLogMinor X V (Φ I) ≠ 0 := by
  rw [hIndexJ]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hz j j.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => hI i)

theorem combined_chart_penalty_le (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2)) (I : Fin r → σ → σ ⊕ ν) (w : FinitePlace F) :
    chartPrimePenalty (fun K s => X (K s)) (Φ I) w ≤ ∑ i, relativePrimePenalty z (x i) (I i) w + basePrimePenalty z w := by
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => relative_prime_penalty_nonneg z (x i) (I i) w
  by_cases hk : ∃ k, w (X (Φ I k)) ≠ 1
  · rw [chart_penalty_eq_log_norm hk]
    by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
    · obtain ⟨k, hk⟩ := hk
      rcases k with j | q
      · rw [hX₁] at hk
        exact absurd (hg j (hz j j.2)) hk
      · rw [hX₂] at hk
        have h1 := relative_penalty_eq_log_norm (x := x q.1) hg hk
        have h2 : relativePrimePenalty z (x q.1) (I q.1) w ≤ ∑ i, relativePrimePenalty z (x i) (I i) w :=
          Finset.single_le_sum (fun i _ => relative_prime_penalty_nonneg z (x i) (I i) w) (Finset.mem_univ q.1)
        linarith [base_penalty_nonneg z w]
    · rw [base_penalty_eq_log_norm hg]
      linarith
  · rw [chart_penalty_eq_zero hk]
    linarith [base_penalty_nonneg z w]

theorem sum_relative_det_le_chart_sum (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2))
    (hIndexJ : ∀ I, tangentLogMinor X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, tangentLogMinor (x i) (v i) (I i))
    (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν)
    (ha : ∀ i w, tangentLogMinor (x i) (v i) (a i w) ≠ 0) (hb : ∀ i w, tangentLogMinor (x i) (v i) (b i w) ≠ 0) :
    ∑ i, relativeDeterminantSum z (x i) (v i) (a i) (b i) ≤ placeLogSum (tangentLogMinor X V) (fun K s => X (K s))
      (fun w => Φ fun i => a i w) (fun w => Φ fun i => b i w) + 2 * ∑ j, logHeight₁ (z j) := by
  obtain ⟨c, hcDef⟩ : ∃ c : F, c = ∏ j : U, z j := ⟨_, rfl⟩
  have hc : c ≠ 0 := hcDef ▸ Finset.prod_ne_zero_iff.2 fun j _ => hz j j.2
  have hJ' : ∀ I, tangentLogMinor X V (Φ I) = c⁻¹ * ∏ i, tangentLogMinor (x i) (v i) (I i) := fun I => by
    rw [hIndexJ, Finset.prod_inv_distrib, hcDef]
  obtain ⟨s, hs⟩ : ∃ s : Finset (FinitePlace F), ∀ w ∉ s, w c = 1 ∧ (∀ j, z j ≠ 0 → w (z j) = 1) ∧
      (∀ i l, x i l ≠ 0 → w (x i l) = 1) ∧
        ∀ i I, tangentLogMinor (x i) (v i) I ≠ 0 → w (tangentLogMinor (x i) (v i) I) = 1 := by
    have hfin := ((finite_nonunit_places c).union (Set.finite_iUnion fun j => finite_nonunit_places (z j))).union
      ((Set.finite_iUnion fun p : Fin r × (σ ⊕ ν) => finite_nonunit_places (x p.1 p.2)).union
        (Set.finite_iUnion fun p : Fin r × (σ → σ ⊕ ν) => finite_nonunit_places (tangentLogMinor (x p.1) (v p.1) p.2)))
    refine ⟨hfin.toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_and, not_not, Prod.forall] at hw
    exact ⟨hw.1.1 hc, hw.1.2, hw.2.1, hw.2.2⟩
  rw [chart_sum_eq_sum_sub_penalty]
  unfold relativeDeterminantSum
  refine sum_local_bounds_by_product_formula hc s _ _ _ _ (basePrimePenalty z) _ ?_ ?_ ?_ (sum_base_penalty_le_twice_height z s)
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (tangentLogMinor (x i) (v i) (a i w)) ≠ 0 := fun i => by simpa using ha i w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i), ← Finset.mul_sum]
    ring
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (tangentLogMinor (x i) (v i) (b i w)) ≠ 0 := fun i => by simpa using hb i w
    have hLogBound5 := combined_chart_penalty_le hz hX₁ hX₂ (fun i => b i w) w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i),
      Finset.sum_sub_distrib]
    linarith
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hs w hw
    have hx : ∀ i s, w (x i (b i w s)) = 1 := fun i s =>
      h3 i _ (coord_ne_zero_of_log_det_ne_zero (hb i w) s)
    refine ⟨fun i => ?_, ?_, h1⟩
    · rw [h4 i _ (hb i w), Real.log_one, relative_penalty_eq_zero_of_units (hx i), sub_zero]
    · rw [hJ', map_mul, map_inv₀, h1, map_prod, Finset.prod_eq_one fun i _ => h4 i _ (hb i w), inv_one, one_mul,
        Real.log_one, chart_penalty_eq_zero, sub_zero]
      rintro ⟨k, hk⟩
      rcases k with j | q
      · rw [hX₁] at hk
        exact hk (h2 j (hz j j.2))
      · rw [hX₂] at hk
        exact hk (hx q.1 q.2)

end Product

theorem exists_relative_bound_of_sum_le {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {r : ℕ}
    (hr : 0 < r) (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F) (E : Fin r → ℝ)
    (h : ∀ (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν),
      (∀ i w, tangentLogMinor (x i) (v i) (a i w) ≠ 0) → (∀ i w, tangentLogMinor (x i) (v i) (b i w) ≠ 0) →
        ∑ i, relativeDeterminantSum z (x i) (v i) (a i) (b i) ≤ ∑ i, E i) :
    ∃ i, CorrectedPlaceLogSumBound z (x i) (v i) (E i) := by
  by_contra hNonzero
  have hi : ∀ i, ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, tangentLogMinor (x i) (v i) (a w) ≠ 0) ∧ (∀ w, tangentLogMinor (x i) (v i) (b w) ≠ 0) ∧
        E i < relativeDeterminantSum z (x i) (v i) a b := by
    intro i
    have hs : ¬ CorrectedPlaceLogSumBound z (x i) (v i) (E i) := fun hs => hNonzero ⟨i, hs⟩
    rw [relative_bound_iff_det_sum_le] at hs
    push Not at hs
    exact hs
  choose a b ha hb hlt using hi
  have hsum := h a b ha hb
  have hlt' : ∑ i, E i < ∑ i, relativeDeterminantSum z (x i) (v i) (a i) (b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hlt i
  linarith

end RelativeDeterminantAveraging

end ArithmeticResults.RelativeHeightBounds
