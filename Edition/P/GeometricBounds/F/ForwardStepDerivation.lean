/- Reading edition
Derives the forward step by combining monotonicity of frame and divisorial bounds with
closure of rational spans under scalar and integer multiplication, applied to spanning
families satisfying form conditions.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace derive_forward_step

theorem alg_of_size_mono2 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem valuation_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : IsBoundedDivisorial s τ O) (hs : s ≤ s') : IsBoundedDivisorial s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => alg_of_size_mono2 (hs' i) hs, hP⟩

theorem graded_family_mono15 {d s s' N : ℕ} {X : DifferentialFieldPresentation d} {e : Fin N →
    X.K} (h : X.StructuralData s e) (hs : s ≤ s') :
    X.StructuralData s' e :=
  ⟨h.1.trans hs, fun i => alg_of_size_mono2 (h.2 i) hs⟩

theorem has_divisorial_bound_of_is_form {d m : ℕ} {X : DifferentialFieldPresentation d} {f : X.K} (h :
    X.IsForm2 m f) : X.HasDivisorialBound m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem mul_mem_rational_span_mul {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ rationalSpan e) : c * f ∈ rationalSpan (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem int_mul_mem_rational_span {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ rationalSpan e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev toIndependentParameterField12 {d : ℕ} (X : DifferentialFieldPresentation d) : IndependentParameterField :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end derive_forward_step

open derive_forward_step in
theorem derive_forward_step : BoundedSpanReductionOfLift := by
  intro G G' hLift2 hS hCut relativeDegreeError hSpanAux2 s d L m j N X e hy he hLBound hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := hLift2.1
  have hMAux8 := hS.1
  have hResult2 := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, hBounds2⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      AlgOfSize2 (G^[3] s) X.τ c ∧ IsBoundedDivisorial (G^[3] s) X.τ O ∧ AlgOfSize2 (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ rationalSpan e, (∀ a, X.IsForm2 m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases hlog : ∀ a, X.HasDivisorialBound m (X.y a ^ j * e l)
    · have hBadCard : ∃ O, X.Good O ∧ ¬ X.HasApproximateUnitBound O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨hlog, h⟩
      obtain ⟨O, hGood, hreg⟩ := hBadCard
      rcases hSpanAux2 s d L m X (e l) O hy hLBound (by omega) (by omega) (he.2 l) hGood with h | h
      · exact absurd h hreg
      obtain ⟨O', l', hOff2, hl', hout, hBounds2⟩ := h
      have h1 : AlgOfSize2 (G s) X.τ ((1 : ℤ) : X.K) :=
        ((hMAux8 (toIndependentParameterField12 X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have hGProperty : G s ≤ G^[3] s := up (hG.growth_le_step hs0) (by norm_num)
      refine ⟨1, O', l', ?_, valuation_size_mono hOff2 hGProperty, alg_of_size_mono2 hl' hGProperty, by simpa using hout, ?_⟩
      · simpa using alg_of_size_mono2 h1 hGProperty
      · intro f _ hf
        have := hBounds2 f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at hlog
      obtain ⟨a, ha⟩ := hlog
      have hq : QuotOfSize2 s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : AlgOfSize2 (G s) X.τ (X.y a ^ j) := (hResult2 (toIndependentParameterField12 X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : AlgOfSize2 (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, AlgOfSize2 (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        alg_of_size_mono2 ((hMAux8 (toIndependentParameterField12 X) (G^[1] s) _ _ hc1
          (alg_of_size_mono2 (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.growth_le_step le_rfl)
      have hF := relativeDegreeError (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (graded_family_mono15 hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', hOff2, hl', hout, hBounds2⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.growth_le_step le_rfl
      refine ⟨X.y a ^ j, O', l', alg_of_size_mono2 hc1 (up le_rfl (by norm_num)),
        valuation_size_mono hOff2 h3, alg_of_size_mono2 hl' h3, hout, ?_⟩
      intro f hf hForms
      exact hBounds2 _ ⟨mul_mem_rational_span_mul e _ f hf, has_divisorial_bound_of_is_form (hForms a)⟩
  have hφ : ∀ i, AlgOfSize2 (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : AlgOfSize2 (G^[4] s) X.τ (c * e i) :=
      (hMAux8 (toIndependentParameterField12 X) (G^[3] s) _ _ hc (alg_of_size_mono2 (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (hMAux8 (toIndependentParameterField12 X) (G^[4] s) _ _ h4 (alg_of_size_mono2 hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, hNonneg, hAStep, hAEstimate2⟩ := hCut (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (graded_family_mono15 hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (valuation_size_mono hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, hiBound3⟩ := Function.ne_iff.mp hNonneg
  have hPivotNeZero : A i0 ≠ 0 := hiBound3
  have hAK : ∀ i, AlgOfSize2 (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (hMAux8 (toIndependentParameterField12 X) (G^[6] s) (e l) (e l) (alg_of_size_mono2 (he.2 l) (up hs0 (by norm_num)))
      (alg_of_size_mono2 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((hAStep i).trans (Nat.pow_le_pow_right (by norm_num) (hG.growth_le_step le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (hLift2.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (int_mul_mem_rational_span e _ _) (int_mul_mem_rational_span e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), AlgOfSize2 (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (hMAux8 (toIndependentParameterField12 X) (G^[7] s) _ _ (hAK i) (alg_of_size_mono2 (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : AlgOfSize2 (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (hMAux8 (toIndependentParameterField12 X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (hMAux8 (toIndependentParameterField12 X) (G^[9] s) _ _
      (alg_of_size_mono2 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact alg_of_size_mono2 hsum (hLift2.le (hG.growth_le_step (i := 9) le_rfl) (by norm_num))
  · intro f hf hForms
    have hfLocal := hBounds2 f hf hForms
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert hfLocal using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := hAEstimate2 q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr hPivotNeZero
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K) =
        -((q i0 : X.K) * (A i0 : X.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : X.K) / (A i0 : X.K) *
          ((A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K)) / (A i0 : X.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : X.K) * e i0 + ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
