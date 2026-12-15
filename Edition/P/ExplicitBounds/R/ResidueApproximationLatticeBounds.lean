/- Reading edition
Propagates residue approximation bounds through joins, meets and lattice expressions,
compares subobjects sharing an approximation, and supplies explicit bounds for stage
representatives.
-/

import P.ExplicitBounds.F.FiltrationStepTargetApproximation
import P.ExplicitBounds.C.ChainIndexWeightsAndShears
import P.ExplicitBounds.M.MultiShearRenamingAndInvariance
import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem dist_sup_sup_le_add2 {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ a') (b ⊔ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), ValuedLattice.valDist_sup_le a b a']

private theorem dist_inf_inf_le_add2 {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ a') (b ⊓ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), ValuedLattice.valDist_inf_le a b a']

private theorem combined_degree_error_le_mu {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}
    (h : K.NumericalBounds3) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have hDivSmall := h.hundred_mul_q_pow_le_real (i := 9) (j := 20) (by norm_num)
  have hQ := h.q_pow_pos 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.mu_nonneg
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.budgetBounds.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.degree_budget_pos, h.q_pow_pos 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace PrimeFrame
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeFrame K dep τ}

theorem approximatesResidues.mono (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {T : A.M.Sub Unit}
    {U : ResidueSubobjectFamily A n (IsPlaneNorm dep)} {ϱ secondWeight : ℝ} {c c' : ℕ} (hT : a.approximatesResidues T U ϱ c)
    (hGammaLe10 : ϱ ≤ secondWeight) (hc : c ≤ c') : a.approximatesResidues T U secondWeight c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := height_prime_laws_hold
  obtain ⟨hSub9, hSup6, hBoxLe2⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨hSub9, hSup6.trans (mul_le_mul_of_nonneg_right hc' h.degree_budget_pos.le),
    hmono K.level _ _ _ _ hBoxLe2 (mul_le_mul_of_nonneg_right hc' h.mu_nonneg)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hGammaLe10⟩⟩

private theorem approximatesResidues.sup_and_inf (h : K.NumericalBounds3) {T T' : A.M.Sub Unit}
    {U U' : ResidueSubobjectFamily A n (IsPlaneNorm dep)} {ϱ secondWeight : ℝ} {c c' : ℕ} (hT : a.approximatesResidues T U ϱ c)
    (hT' : a.approximatesResidues T' U' secondWeight c') (hc : c + c' ≤ K.Q ^ 9) :
    a.approximatesResidues (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.approximatesResidues (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := height_prime_laws_hold
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := LatticeReductionBounds.lattice_reduction_estimates
  obtain ⟨hSub9, hSup6, hBoxLe2⟩ := hT
  obtain ⟨hSub, hSup, hBoxLe⟩ := hT'
  obtain ⟨-, hi, hIndep8, hDetNeZero⟩ := hI A d T T' hSub9 hSub
  have hD := h.degree_budget_pos
  have hDefectSumLe : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.localJoinDefect P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P T T' :=
      (AuxiliaryTheory.LocalRelations.summable_log_mul_join_defect d hSub9 hSub).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold LatticeReductionBounds.totalJoinDefect at hi
    simp only [mul_comm (A.localJoinDefect _ T T')]
    linarith
  have hDefectEstimate := hsum K.level (fun P => A.localJoinDefect P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.q_pow_pos 60; positivity) hDefectSumLe
  have hCombinedBound := hand K.level _ _ _ _ (hand K.level _ _ _ _ hBoxLe2 hBoxLe) hDefectEstimate
  have hTotalBound : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [combined_degree_error_le_mu h hc]
  refine ⟨⟨ArithmeticModel.generated_sup hSub9 hSub, ?_, hmono K.level _ _ _ _ hCombinedBound hTotalBound
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨ArithmeticModel.generated_inf hSub9 hSub, ?_, hmono K.level _ _ _ _ hCombinedBound hTotalBound
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' hSub9 hSub).1, dist_sup_sup_le_add2 (A.red P T) (A.red P T') (U P E) (U' P E),
      ValuedLattice.valDist_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' hSub9 hSub).2, dist_inf_inf_le_add2 (A.red P T) (A.red P T') (U P E) (U' P E),
      ValuedLattice.valDist_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem approximatesResidues.sup2 (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {T T' : A.M.Sub Unit}
    {U U' : ResidueSubobjectFamily A n (IsPlaneNorm dep)} {ϱ secondWeight : ℝ} {c c' : ℕ} (hT : a.approximatesResidues T U ϱ c)
    (hT' : a.approximatesResidues T' U' secondWeight c') (hc : c + c' ≤ K.Q ^ 9) :
    a.approximatesResidues (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.sup_and_inf h hT' hc).1

theorem approximatesResidues.inf2 (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {T T' : A.M.Sub Unit}
    {U U' : ResidueSubobjectFamily A n (IsPlaneNorm dep)} {ϱ secondWeight : ℝ} {c c' : ℕ} (hT : a.approximatesResidues T U ϱ c)
    (hT' : a.approximatesResidues T' U' secondWeight c') (hc : c + c' ≤ K.Q ^ 9) :
    a.approximatesResidues (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.sup_and_inf h hT' hc).2

private theorem approximatesResidues.eval_exact_error (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → ResidueSubobjectFamily A n (IsPlaneNorm dep)) (ϱ : ℝ) (c : ℕ) (x : LatticeExpression α)
    (hx : x.everyAtom fun i => a.approximatesResidues (f i) (U i) ϱ c) (hw : atomCount x * (c + 1) ≤ K.Q ^ 9) :
    a.approximatesResidues (x.eval f) (fun P E => x.eval fun i => U i P E)
      (atomCount x * ϱ + ((atomCount x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (atomCount x * (c + 1) - 1) := by
  induction x with
  | atom i => exact approximatesResidues.mono h hs hx (by simp [atomCount]) (by simp [atomCount])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (CoordinateModels.AuxiliaryEstimate.one_le_atomCount x)
    have hwy := Nat.mul_le_mul_right (c + 1) (CoordinateModels.AuxiliaryEstimate.one_le_atomCount y)
    change (atomCount x + atomCount y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).sup_and_inf h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [atomCount]; push_cast; ring
    · simp only [atomCount]; rw [add_mul]; omega

theorem approximatesResidues.eval (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → ResidueSubobjectFamily A n (IsPlaneNorm dep)) (ϱ : ℝ) (c : ℕ) (x : LatticeExpression α)
    (hx : x.everyAtom fun i => a.approximatesResidues (f i) (U i) ϱ c) (hw : atomCount x * (c + 1) ≤ K.Q ^ 9) :
    a.approximatesResidues (x.eval f) (fun P E => x.eval fun i => U i P E)
      (atomCount x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (atomCount x * (c + 1)) := by
  refine (approximatesResidues.eval_exact_error h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ atomCount x := by exact_mod_cast CoordinateModels.AuxiliaryEstimate.one_le_atomCount x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem approximatesResidues.dist_le_of_common_approximation (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    {T T' : A.M.Sub Unit} {U : ResidueSubobjectFamily A n (IsPlaneNorm dep)} {ϱ secondWeight : ℝ} {c c' : ℕ}
    (hT : a.approximatesResidues T U ϱ c) (hT' : a.approximatesResidues T' U secondWeight c') (hc : c + c' ≤ K.Q ^ 9) :
    ValuedLattice.dist2 T T' ≤ 2 * (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.sup_and_inf h hT' hc
  obtain ⟨B₃, hThirdSetBound, h₃⟩ := (ScaleParameters.frame_conditions_of_size_bounds (Z' :=
      a.frame) h 1 a.hCoordFamily (fun α => (a.size α).2)
    (card_indexTypes_le_pow h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    coupling_laws_hold
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.hundred_mul_q_pow_le_nat (i := 9) (j := 60) (by norm_num)
    have := h.one_le_q_pow_nat 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPrimeDivisor, hOutsideUnion⟩ : ∃ P ∈ K.level.primeDivisors, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! hNonzero
    have hcard : (K.level.primeDivisors.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => hNonzero P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.cardLarge, mul_le_mul_of_nonneg_right h2 h.mu_nonneg]
  obtain ⟨E, hE⟩ := h₃ P hPrimeDivisor fun hB => hOutsideUnion (by simp [hB])
  have hMonoEstimate := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.pi_lower_bounds.1])
  have hd₁ := (h₁ P hPrimeDivisor fun hB => hOutsideUnion (by simp [hB])).2 E hMonoEstimate
  have hd₂ := (h₂ P hPrimeDivisor fun hB => hOutsideUnion (by simp [hB])).2 E hMonoEstimate
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := ValuedLattice.abs_val_sub_le_valDist (A.red P (T ⊔ T')) (U P E)
  have v₂ := ValuedLattice.abs_val_sub_le_valDist (A.red P (T ⊓ T')) (U P E)
  rw [show ValuedLattice.val (A.red P (T ⊔ T')) = ValuedLattice.val (T ⊔ T') from A.dim_red P _, abs_le] at v₁
  rw [show ValuedLattice.val (A.red P (T ⊓ T')) = ValuedLattice.val (T ⊓ T') from A.dim_red P _, abs_le] at v₂
  change ValuedLattice.val (T ⊔ T') - ValuedLattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem StageRepresentatives.renamed_rep_of_frame_agreement (h : K.NumericalBounds3) (V :
    a.StageRepresentatives) {g : finiteRenamingGroup} {z : ι → ℤ}
    {s t : SignedDigitExpansion dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : FamilyDisagreementBound (renameFamily g a.frame) (G.survives dep z a.frame) K.π) :
    K.representsWeights (G.survives dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.levelLambdaDivPow 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.hCoordFamily.1).change_frame (i := 99) h hoff).mono h
    (h.scaled_lambda_antitone (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem StageRepresentatives.step_approx_of_renamed_rep (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (V : a.StageRepresentatives) {g : finiteRenamingGroup} {z : ι → ℤ} {s t : SignedDigitExpansion dep →
        ℝ≥0} (l : ℤ) (hw : admissibleWeights s t)
    (hy : K.representsWeights (G.survives dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.levelLambdaDivPow 52) 90 1) :
    a.approximatesResidues (LocalDegreeBounds.renameSubobject A g ((V.rep s t).step l)) (a.residueStep z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.step_approx_target_model h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem StageRepresentatives.step_approx_and_zero_shift (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (V : a.StageRepresentatives)
    (g : finiteRenamingGroup) (z : ι → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (l : ℤ) (hw : admissibleWeights s t)
    (hoff : FamilyDisagreementBound (renameFamily g a.frame) (G.survives dep z a.frame) K.π) :
    a.approximatesResidues (LocalDegreeBounds.renameSubobject A g ((V.rep s t).step l)) (a.residueStep z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.approximatesResidues (LocalDegreeBounds.renameSubobject A g ((V.rep s t).step l)) (a.residueStep 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.renamed_rep_of_frame_agreement h hw.1 hoff
  refine ⟨V.step_approx_of_renamed_rep h hs l hw hy, fun hle => V.step_approx_of_renamed_rep h hs l hw ?_⟩
  exact (ScaleParameters.approxFiltration_survives_iff _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((ScaleParameters.approxFiltration_survives_iff _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem StageRepresentatives.stage_approximation_bounds (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (V : a.StageRepresentatives)
    (x : G.StageDatum dep (ι → ℤ)) (hx : a.admissibleStage x) :
    a.approximatesResidues (V.stageSubobject x) (V.stageResidueFamily x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.approximatesResidues (V.stageSubobject x) (a.residueStep x.y x.s x.t (x.β * K.levelScale)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.move_agreeOff_digit_image x.y hx.1
  refine ⟨(V.step_approx_and_zero_shift h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have hLevelSpec := V.levelBounds x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.levelScale| ≤
      2 * K.levelLambdaDivPow 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hLevelSpec.1, hLevelSpec.2]
  have hT := a.step_approx_target_model h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.renamed_rep_of_frame_agreement h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.levelLambdaDivPow 4) / K.lambdaScale = 4 / (K.Q : ℝ) ^ 4 := by
    rw [ScaleParameters.scaled_lambda_eq_div_pow]
    field_simp [h.lambda_pos.ne', (h.q_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.q_pow_pos 4) (h.q_pow_mono (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end PrimeFrame

end ArithBounds.InfiniteDepthScaling
