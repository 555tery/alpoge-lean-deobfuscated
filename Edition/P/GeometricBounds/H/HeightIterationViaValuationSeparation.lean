/- Reading edition
Shows rational spans are preserved under scaled chart maps and that non reducible elements
are separated by a valuation ring, combining these to prove the height iteration estimate.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace height_iteration_estimate

theorem alg_of_size_mono2 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem valuation_subring_bound_mono2 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : IsBoundedDivisorial s τ O) (hs : s ≤ s') : IsBoundedDivisorial s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => alg_of_size_mono2 (hs' i) hs, hP⟩

theorem graded_family_mono12 {n r s s' : ℕ} {X : DifferentialField n} {e : Fin r → X.K} (h : X.StructuralData s e) (hs : s ≤ s') :
    X.StructuralData s' e :=
  ⟨h.1.trans hs, fun i => alg_of_size_mono2 (h.2 i) hs⟩

theorem has_point_expansion_mono5 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : HasBoundedFieldGenerators g z) (hg : g ≤ g') : HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => alg_of_size_mono2 (hw l) hg, hgen⟩

theorem int_smul_mem_span {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ rationalSpan e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev toIndependentParameterField10 {n : ℕ} (X : DifferentialField n) : IndependentParameterField :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem mul_sum_smul_distrib {n N : ℕ} {B : DifferentialField n} (C : Extension5 B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mul_mem_span_of_mem_span {n N : ℕ} {B : DifferentialField n} (C : Extension5 B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ rationalSpan e) : C.a * C.ι (y * f) ∈ rationalSpan (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (mul_sum_smul_distrib C y e q 1).symm⟩

theorem alg_of_size_log_chart_scaled_product {G : ℕ → ℕ} (hG : Good G) (hML : CoordinateFieldEmbeddingFacts)
    (hS : Size2.BoxEstimates G) {s n N : ℕ}
    {P : SectionProblem n} {e : Fin N → P.B.K} (hP : P.Size2 s) (he : P.B.StructuralData s e) :
    ∀ C ∈ P.log, ∀ i j, AlgOfSize2 (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.lowerTail s).le
  have h1 : AlgOfSize2 (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (toIndependentParameterField10 P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : AlgOfSize2 (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (toIndependentParameterField10 C.Y) (G s) _ _ (alg_of_size_mono2 (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem exists_separating_valuation_of_not_reduced {G : ℕ → ℕ} (hG : Good G) (hML : CoordinateFieldEmbeddingFacts)
    (hS : Size2.BoxEstimates G)
    (hLogLeS : DivisorialBoundSeparation G) (hRS : ApproximateUnitBoundOrSeparation G) {s n L N : ℕ} {P : SectionProblem n}
    {e : Fin N → P.B.K} (hP : P.Size2 s) (he : P.B.StructuralData s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.SatisfiesLogAndRegularBounds L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      IsBoundedDivisorial (G^[3] s) C.Y.τ O ∧ AlgOfSize2 (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ rationalSpan e, (∀ k, P.IsGlobalSection 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.growth_le_step le_rfl
  have hw := alg_of_size_log_chart_scaled_product hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases hlog : ∀ C ∈ P.log, C.Y.HasDivisorialBound C.t P.m (C.a * C.ι (P.y i * e l))
  · have hBadCard : ∃ C ∈ P.reg, ∃ O, ContainsRationalsAndCoordinates O C.t ∧
        ¬ C.Y.HasApproximateUnitBound O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨hlog, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := hBadCard
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (has_point_expansion_mono5 hCs.1 h2) (graded_family_mono12 hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', hOff2, hl', hout, hBounds2⟩ := h
    refine ⟨C, P.sub hC, i, O', l', valuation_subring_bound_mono2 hOff2 h3, alg_of_size_mono2 hl' h3, hout, ?_⟩
    intro f _ hSolution
    exact hBounds2 _ (by simpa using (hSolution i).2 C hC)
  · push Not at hlog
    obtain ⟨C, hC, hnot⟩ := hlog
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', hOff2, hl', hout, hBounds2⟩ := hLogLeS (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (has_point_expansion_mono5 hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (graded_family_mono12 hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', valuation_subring_bound_mono2 hOff2 h3, alg_of_size_mono2 hl' h3, hout, ?_⟩
    intro f hf hSolution
    exact hBounds2 _ ⟨mul_mem_span_of_mem_span C _ e f hf, by simpa using (hSolution i).1 C hC⟩

end height_iteration_estimate

open height_iteration_estimate in
theorem height_iteration_estimate : BasisShrinkingReduction := by
  intro hML G G' hLift2 hS hB2 hLogLeS hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := hLift2.1
  have hMAux8 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, hBounds2⟩ := exists_separating_valuation_of_not_reduced hG hML hS hLogLeS hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := alg_of_size_log_chart_scaled_product hG hML hS hP he C hC i
  have hφ : ∀ j, AlgOfSize2 (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (hMAux8 (toIndependentParameterField10 C.Y) (G^[3] s) _ _ (alg_of_size_mono2 (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, hNonneg, hAStep, hAEstimate2⟩ := ((hB2 (G^[4] s) n C.Y
    (has_point_expansion_mono5 hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (valuation_subring_bound_mono2 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, hiBound3⟩ := Function.ne_iff.mp hNonneg
  have hPivotNeZero : A i0 ≠ 0 := hiBound3
  have hAK : ∀ j, AlgOfSize2 (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (hMAux8 (toIndependentParameterField10 P.B) (G^[6] s) (e l) (e l) (alg_of_size_mono2 (he.2 l) (up hs0 (by norm_num)))
      (alg_of_size_mono2 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((hAStep j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.growth_le_step (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (hLift2.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (int_smul_mem_span e _ _) (int_smul_mem_span e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), AlgOfSize2 (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (hMAux8 (toIndependentParameterField10 P.B) (G^[7] s) _ _ (hAK j)
        (alg_of_size_mono2 (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : AlgOfSize2 (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (hMAux8 (toIndependentParameterField10 P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (hMAux8 (toIndependentParameterField10 P.B) (G^[9] s) _ _
      (alg_of_size_mono2 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact alg_of_size_mono2 hsum (hLift2.le (hG.growth_le_step (i := 9) le_rfl) (by norm_num))
  · intro f hf hForms
    have hfLocal := hBounds2 f hf hForms
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← mul_sum_smul_distrib]; exact hfLocal
    have hq := hAEstimate2 q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr hPivotNeZero
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end ArithmeticCore.MilnorWood2.Cone
