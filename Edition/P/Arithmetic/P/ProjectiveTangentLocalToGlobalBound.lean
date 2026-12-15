/- Reading edition
Combines local tangent size estimates with finite place discriminant bounds to control
their weighted logarithmic sum by a Jacobian term and exceptional prime contributions.
-/

import P.Arithmetic.P.ProjectiveRatioTangentWitnesses
import P.Arithmetic.F.FinitePlaceSupportAndFormEvaluation
import P.Arithmetic.G.GlobalLogJacobianComparison

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria.Compatibility NumberField

namespace Data2

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : Data2 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def localLogSize (V : D.T → F) (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (w : AbsoluteValue F ℝ) : ℝ :=
  Real.log (localLogDerivativeSize w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e)

theorem local_log_size_sum_bound (hSetup26 : FinitePlaceRamificationDiscriminantBounds)
    (hom : ∀ c, (D.numerator5 c).IsHomogeneous (D.indexWeight c) ∧ (D.den c).IsHomogeneous (D.indexWeight c))
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j)) {g : ℕ} (V : D.T → F) (hV : TangentToBoundedRelations g D.x V)
    (hrel : ∀ l, Bounded2 g (D.rel l)) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (hNonzero : ∃ a, D.filtration V a ≠ 0)
    (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (hb : ∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w)))
    (hk : ∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) :
    (Function.support fun w : FinitePlace F => D.localLogSize V b k w.1).Finite ∧
      ∃ (a' : InfinitePlace F → D.T) (b' : FinitePlace F → D.T),
        ∑ v : InfinitePlace F, v.mult * D.localLogSize V b k v.1 + ∑ᶠ w : FinitePlace F, D.localLogSize V b k w.1 ≤
          placeLogSum (fun l => V l / D.x l) (fun l (_ : Unit) => D.x l) a' b' +
            ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j),
              importedCharts.logNorm2 w := by
  classical
  obtain ⟨q, nn, hq, -⟩ := hSetup26 F
  have hpk := fun w : AbsoluteValue F ℝ => D.representativeOrZero hom V hV hrel hNonzero hD w (b w) (k w) (hb w) (hk w)
  choose lw hpos hCover61 using hpk
  have hr0 : ∀ w : AbsoluteValue F ℝ, V (lw w) / D.x (lw w) ≠ 0 := fun w h => by
    have h1 := hpos w
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  have hBase4 : ∀ w : FinitePlace F, w (V (lw w.1) / D.x (lw w.1)) = 1 → w (D.x (lw w.1)) = 1 →
      D.localLogSize V b k w.1 = 0 := fun w h1 h2 => by
    unfold localLogSize
    rcases hCover61 w.1 with ⟨h3, -⟩ | ⟨j, -, h3⟩
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1)) * w (D.x (lw w.1))) = 0
      rw [h1, h2, mul_one, Real.log_one]
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1))) = 0
      rw [h1, Real.log_one]
  have hS : (Function.support fun w : FinitePlace F => D.localLogSize V b k w.1).Finite := by
    refine (finite_places_nonunit_support (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    exact hw (hBase4 w (hcon (.inl (lw w.1)) (hr0 w.1)) (hcon (.inr (lw w.1)) (D.x_ne_zero _)))
  refine ⟨hS, fun v => lw v.1, fun w => lw w.1, val_sum_le_log_card (D.localLogSize V b k)
    (fun w => ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), importedCharts.logNorm2 w)
    _ _ _ _ ?_ ?_ hS ?_ ?_⟩
  · intro v
    have hx0 : 0 < v.1 (D.x (lw v.1)) := v.1.pos (D.x_ne_zero _)
    change Real.log (localLogDerivativeSize v.1 D.y (D.v V) (b v.1) (fun j => D.p j (k v.1 j)) D.e) ≤
      Real.log (v.1 (V (lw v.1) / D.x (lw v.1)))
    rcases hCover61 v.1 with ⟨h1, h2⟩ | ⟨j, -, h1⟩
    · rw [h1, Real.log_mul (hpos v.1).ne' hx0.ne']
      have h3 : Real.log (v.1 (D.x (lw v.1))) ≤ 0 := Real.log_nonpos hx0.le h2
      linarith
    · rw [h1]
  · intro w
    have hx0 : 0 < w.1 (D.x (lw w.1)) := w.1.pos (D.x_ne_zero _)
    have hGramLower : 0 ≤ ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), importedCharts.logNorm2 w :=
      finsum_nonneg fun _ => Real.log_natCast_nonneg _
    change Real.log (localLogDerivativeSize w.1 D.y (D.v V) (b w.1) (fun j => D.p j (k w.1 j)) D.e) ≤ _
    rcases hCover61 w.1 with ⟨h1, h2⟩ | ⟨j, hj, h1⟩
    · rw [h1, Real.log_mul (hpos w.1).ne' hx0.ne']
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hlt : w.1 (D.x (lw w.1)) < 1 := lt_of_le_of_ne h2 hne1
        have hle := Real.log_le_log hx0 ((hq w).2.2.2 _ hlt)
        rw [Real.log_inv] at hle
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + Real.log (w.1 (D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + _
        linarith
      · have hFirst : w.1 (D.x (lw w.1)) = 1 := by
          push_neg at h
          exact h ()
        rw [hFirst, Real.log_one]
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + 0 ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
    · rw [h1]
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hyb : 0 < w.1 (D.y (b w.1)) := (w.1.pos D.hb₀).trans_le (hb w.1 D.b₀)
        have hxl : D.x (lw w.1) = aeval D.y (D.p j (k w.1 j)) / D.y (b w.1) ^ D.e j := by
          unfold Data2.x
          rw [hj]
          simp [Data2.numerator5, Data2.den]
        have hP := finite_place_aeval_homogeneous_le w (hp j (k w.1 j)) D.y (b w.1) (hb w.1)
        have hPos4 : 0 < w.1 (D.y (b w.1)) ^ D.e j := pow_pos hyb _
        have hLeOne2 : w.1 (D.x (lw w.1)) ≤ 1 := by
          rw [hxl, map_div₀, map_pow, div_le_one hPos4]
          exact hP
        have hlt : w.1 (aeval D.y (D.p j (k w.1 j))) < w.1 (D.y (b w.1)) ^ D.e j := by
          have h3 := lt_of_le_of_ne hLeOne2 hne1
          rwa [hxl, map_div₀, map_pow, div_lt_one hPos4] at h3
        have hInf : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j :=
          ⟨j, fun k' => ⟨b w.1, lt_of_le_of_lt (hk w.1 j k') hlt⟩⟩
        rw [finsum_eq_if, if_pos hInf]
        unfold importedCharts.logNorm2
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        linarith
      · change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
  · refine (finite_places_nonunit_support (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    apply hw
    have h1 : w (V (lw w.1) / D.x (lw w.1)) = 1 := hcon (.inl (lw w.1)) (hr0 w.1)
    have h2 : w (D.x (lw w.1)) = 1 := hcon (.inr (lw w.1)) (D.x_ne_zero _)
    simp [h1, h2]
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ → μ, ∀ j, aeval D.y (D.p j (k₀ j)) ≠ 0 := ⟨fun j => (hD j).choose,
      fun j => (hD j).choose_spec⟩
    refine (finite_places_nonunit_support (Sum.elim (fun c : κ × ι => aeval D.y (D.p c.1 (k₀ c.1)) / D.y c.2 ^ D.e c.1)
      fun j => aeval D.y (D.p j (k₀ j)))).subset fun w hw => ?_
    have hm : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j := by
      by_contra hc
      apply hw
      change (∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), importedCharts.logNorm2 w) = 0
      rw [finsum_eq_if, if_neg hc]
    obtain ⟨j, hj⟩ := hm
    obtain ⟨a, ha⟩ := hj (k₀ j)
    by_cases hya : D.y a = 0
    · refine ⟨.inr j, hk₀ j, ne_of_lt (lt_of_lt_of_le ha ?_)⟩
      rw [hya, map_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    · refine ⟨.inl (j, a), div_ne_zero (hk₀ j) (pow_ne_zero _ hya), ne_of_lt ?_⟩
      change w (aeval D.y (D.p j (k₀ j)) / D.y a ^ D.e j) < 1
      have hAux3 : 0 < w (D.y a) ^ D.e j := pow_pos (w.1.pos hya) _
      rw [map_div₀, map_pow, div_lt_one hAux3]
      exact ha

end Data2

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
