/- Reading edition
Combines relative valuation bounds, error summation, and prime-block partition union
bounds to specialize the subobject pair inequality and find a coprime prime and
nondegenerate model approximating lattice expression valuations.
-/

import P.ExplicitBounds.L.LatticeExpressionDefectBound
import P.ExplicitBounds.Z.ZeroStepPreservingFiltrationApprox
import P.ExplicitBounds.F.FiltrationDefectAndPairBounds
import P.ExplicitBounds.M.MultiShearRenamingAndInvariance
import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.ExplicitBounds.C.ChainIndexWeightsAndShears
import P.ExplicitBounds.R.ResidueApproximationLatticeBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem rel_nonneg_and_le_one (A : ArithmeticModel) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ ValuedLattice.rel S T ∧ ValuedLattice.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_left),
    (sub_le_self _ (Filtration2.val_nonneg _)).trans ((Filtration2.val_le_total _).trans_eq (A.pl q).mass_eq_one)⟩

private theorem normFromZero_boolIndicator_le_one (A : ArithmeticModel) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
  have hm := (A.pl q).mass_eq_one
  have hsq : norm2 (Filtration2.indicator2 T) ^ 2 ≤ 1 :=
    (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)
  exact (Filtration2.norm_truncation_le hm (Filtration2.indicator2 T)).trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 hsq)

namespace PrimeFrame.StageRepresentatives
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeFrame K dep τ}
  (V : a.StageRepresentatives)

private theorem pair_bound_error_sum_le (h : K.NumericalBounds3) :
    4 + 2 * (K.levelLambdaDivPow 3 * K.J) + 2 * (K.levelLambdaDivPow 10 * K.J) + K.levelLambdaDivPow 10 * K.J +
      K.J * (2 * K.levelLambdaDivPow 60 + 1 + 2 * K.levelLambdaDivPow 10) + 2 * K.levelLambdaDivPow 4 * K.J ≤
        K.levelLambdaDivPow 2 * K.J := by
  have hIndexJ := h.eventually_one_le_J
  have hScaleAux := h.one_le_scaled_lambda (i := 60) le_rfl
  have h₁ := h.hundred_mul_scaled_lambda_le (i := 2) (j := 3) (by norm_num)
  have h₂ := h.hundred_mul_scaled_lambda_le (i := 3) (j := 4) (by norm_num)
  have h₃ := h.hundred_mul_scaled_lambda_le (i := 4) (j := 10) (by norm_num)
  have h₄ := h.hundred_mul_scaled_lambda_le (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.levelLambdaDivPow 3 + 2 * K.levelLambdaDivPow 4 + 5 * K.levelLambdaDivPow 10 + 7 * K.levelLambdaDivPow 60 ≤
      K.levelLambdaDivPow 2 := by
    linarith [h.scaled_lambda_pos 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hIndexJ),
    mul_nonneg (sub_nonneg.2 hScaleAux) (zero_le_one.trans hIndexJ)]

theorem pair_bound_of_filtration_step (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : LatticeExpression (G.StageDatum dep (ι → ℤ))) (hz : a.IsBounded2 z) (hStableSupportingPoint :
        a.hasStableSupportingPoint ω)
    (hω : ∀ l, ω l ≤ 1) (hZeroOfWeightNe : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.everyAtom a.admissibleStage)
    (hx' : x'.everyAtom a.admissibleStage) (hw : atomCount x + atomCount x' ≤ K.Q)
    (hEvalLeSingle : ∀ β, x.eval V.stageSubobject ≤ V.stageSubobject ⟨0, 0, Pi.single β 1, 0⟩)
    (hInfLeRight : (x.eval V.stageSubobject ⊔ x'.eval V.stageSubobject) ⊓
      V.stageSubobject ⟨0, 0, fun β => ω (G.SignedDigitExpansion.slot β), γ⟩ ≤ x'.eval V.stageSubobject) :
    LocalDegreeBounds.joinDefectAway A a.q (x.eval V.stageSubobject) (x'.eval V.stageSubobject) ≤
      γ * K.levelScale * K.J * ValuedLattice.rel (x.eval V.stageSubobject) (x'.eval V.stageSubobject) -
        a.adjustedDegree3 z (x.eval V.stageSubobject) - a.adjustedDegree3 0 (x'.eval V.stageSubobject) +
        K.levelLambdaDivPow 2 * K.J := by
  obtain ⟨p, hPSpec, hPrime5, hSpec8⟩ := hStableSupportingPoint
  set S := x.eval V.stageSubobject
  set T := x'.eval V.stageSubobject
  set c : SignedDigitExpansion dep → ℝ≥0 := fun β => ω (G.SignedDigitExpansion.slot β)
  have hIndexJ : 0 ≤ K.J := h.j_pos.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.exists_rep_approx_step_zero h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.Generated S := (V.eval_stage_generated_and_bounds h hs x hx (le_of_add_le_left hw)).1
  have hT : A.Generated T := (V.eval_stage_generated_and_bounds h hs x' hx' (le_of_add_le_right hw)).1
  have hAdjustedDegreeAux : ∀ U, LocalDegreeBounds.adjustedDegree3 d a.q a.Λ U + K.J * pairing2
      (Filtration2.indicator2 U).center2 y.center2 - K.levelLambdaDivPow
      10 * K.J ≤
      LocalDegreeBounds.adjustedDegree3 d a.q p U := by
    intro U
    have hRepMonoAux := (hPrime5 _ (hrep.mono h (h.scaled_lambda_antitone (by norm_num)) (by norm_num)
      (h.one_le_q_pow_nat 10))).2 (Filtration2.indicator2 U)
    have hΛ := (LocalDegreeBounds.local_degree_estimates.boxSum A d a.q a.Λ a.volume3).1 U 1
    have hp := (LocalDegreeBounds.local_degree_estimates.boxSum A d a.q p hPSpec).1 U 1
    simp only [LocalDegreeBounds.adjustedFiltrationDegree, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (normFromZero_boolIndicator_le_one A a.q U)
      (mul_nonneg (h.scaled_lambda_pos 10).le hIndexJ)
    linarith
  have hJoinMeetDegreeBound : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      LocalDegreeBounds.adjustedDegree3 d a.q p U ≤ K.J * pairing2 (Filtration2.indicator2 U).center2 y.center2 +
          K.levelLambdaDivPow 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.eval_defect_le_gram_add_err h hs ω p (x ⊔ x') hω hPSpec hPrime5 ⟨hx, hx'⟩ hw
    · exact V.eval_defect_le_gram_add_err h hs ω p (x ⊓ x') hω hPSpec hPrime5 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.levelLambdaDivPow 60 + 1 := by
    have hMovedRepAux := (hrep.smul h (a.move z) a.hCoordFamily.1).change_frame h (a.move_agreeOff_digit_image z hz)
    have hframe : K.representsWeights a.frame (G.wt dep 0 c) (a.move z • y) (K.levelLambdaDivPow 60) 99 1 := by
      have := (ScaleParameters.approxFiltration_survives_iff (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.levelLambdaDivPow 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hFrameBound3 := (ScaleParameters.frame_conditions_of_size_bounds h (Z' := a.frame) 1 a.hCoordFamily (fun α => (a.size α).2)
      (card_indexTypes_le_pow h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.hundred_mul_q_pow_le_nat (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.distance_gram_and_norm_bounds h hFrameBound3 hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hInfLe2 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.stageSubobject ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [stageSubobject, a.move_zero]
      exact A.act.one Unit _
    rw [← e]
    exact hInfLeRight
  have hIB := ArithBounds.InfiniteDepthScaling.pair_bound_of_filtration_step d hS hT hPSpec hIndexJ hInfLe2
      (hsub _ hEvalLeSingle) hJoinMeetDegreeBound hAdjustedDegreeAux
    (hSpec8 z hz hZeroOfWeightNe)
  obtain ⟨hr0, hr1⟩ := rel_nonneg_and_le_one A a.q S T
  have hDegreeZeroEq : a.adjustedDegree3 0 T = LocalDegreeBounds.adjustedDegree3 d a.q a.Λ T :=
      by simp [adjustedDegree3, a.move_zero]
  have hDegreeMoveEq : a.adjustedDegree3 z S = LocalDegreeBounds.adjustedDegree3 d a.q (a.move z • a.Λ) S := rfl
  have hLevelAux := (V.levelBounds 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * ValuedLattice.rel S T ≤
      γ * K.levelScale * K.J * ValuedLattice.rel S T + 2 * K.levelLambdaDivPow 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLevelAux hIndexJ) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.scaled_lambda_pos 4).le) hIndexJ) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) hIndexJ
  rw [hDegreeZeroEq, hDegreeMoveEq]
  linarith [pair_bound_error_sum_le h, hIB]

private theorem primeBlockPartition_list_all (S : PrimeFrameData d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.PrimeBlockPartition (sz x * c) (r x)) →
      S.PrimeBlockPartition ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, imported_bound_spec, -⟩ := height_prime_laws_hold
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (imported_bound_spec S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem exists_prime_approx_eval_vals (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (𝒲 : List (LatticeExpression (G.StageDatum dep (ι → ℤ)))) (M : ℤ) (imported_bound_spec : ∀ x ∈ 𝒲, x.everyAtom a.admissibleStage)
    (hw : (𝒲.map atomCount).sum ≤ K.Q) (hM : M ≠ 0) (hAbsMLeExp : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.primeDivisors, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : IsPlaneNorm dep → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |ValuedLattice.val (x.eval V.stageSubobject) -
          ValuedLattice.val (x.eval fun i => a.residueStep i.y i.s i.t (i.β * K.levelScale) P E)| ≤
            atomCount x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := height_prime_laws_hold
  have hμ : 0 ≤ K.μ := h.mu_nonneg
  have hPrimeBlocks : ∀ x ∈ 𝒲, K.level.PrimeBlockPartition (atomCount x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, NondegenerateModApprox ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        ValuedLattice.dist2 (A.red P (x.eval V.stageSubobject))
          (x.eval fun i => a.residueStep i.y i.s i.t (i.β * K.levelScale) P E) ≤
            atomCount x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : atomCount x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have hHundredQLe := h.hundred_mul_q_pow_le_nat (i := 1) (j := 9) (by norm_num)
    have hAtomCountMulLe : atomCount x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at hHundredQLe; omega
    have hEvalEstimate := PrimeFrame.approximatesResidues.eval h hs V.stageSubobject
      (fun i => a.residueStep i.y i.s i.t (i.β * K.levelScale)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((imported_bound_spec x hx).mono fun i hi => (V.stage_approximation_bounds h hs i hi).2) hAtomCountMulLe
    exact hmono K.level _ _ _ _ hEvalEstimate.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hFrameBound3 := (ScaleParameters.frame_conditions_of_size_bounds h (Z' := a.frame) 1 a.hCoordFamily (fun α => (a.size α).2)
    (card_indexTypes_le_pow h hs).2.2).1
  have hExcludeQ : K.level.PrimeBlockPartition 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map atomCount).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.primeDivisors.card := by
    refine h.lt_prime_card_of_le_budget ?_
    have h₁ : ((𝒲.map atomCount).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.q_pow_mono (i := 1) (j := 20) (by norm_num))
        h.j_pos.le
      rw [pow_one] at this
      exact this.trans h.q_pow_twenty_mul_j_le_mu
    have h₃ := h.hundred_mul_q_pow_le_real (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.hundred_le_q_real]) hμ
    linarith [h.one_le_mu]
  obtain ⟨P, hPBound, ⟨⟨hPLower, hTwoPLe⟩, hPrimeBound⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (primeBlockPartition_list_all K.level atomCount (4 * K.μ) _ 𝒲 hPrimeBlocks)
        (hdvd K.level M (K.Q * K.J) hM hAbsMLeExp)) hExcludeQ) hFrameBound3) hcard
  refine ⟨P, hPBound, hPrimeBound, hTwoPLe.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hPLower x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.pi_lower_bounds.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.q_pow_pos 4) (h.q_pow_mono (by norm_num))
  have hRedValEq : ValuedLattice.val (A.red P (x.eval V.stageSubobject)) = ValuedLattice.val (x.eval V.stageSubobject) :=
    A.dim_red P _
  rw [← hRedValEq]
  refine (ValuedLattice.abs_val_sub_le_valDist _ _).trans (hd.trans ?_)
  have hErrorSplit : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end PrimeFrame.StageRepresentatives

end ArithBounds.InfiniteDepthScaling
