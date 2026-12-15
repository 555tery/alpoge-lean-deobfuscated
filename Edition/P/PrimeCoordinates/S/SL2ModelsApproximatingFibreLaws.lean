/- Reading edition
Uses graded SL2 representations built from filtrations at zero, one and infinity to
approximate a projective family by rescaled orbit vectors within an explicit error
decreasing in pʲ.
-/

module

public import P.PrimeCoordinates.B.BinomialStepFiltrationBounds
public import P.PrimeCoordinates.I.IntegerGradingFromComplementaryFlags
public import P.PrimeCoordinates.S.SupportFiberLimitWeightedShift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLawApproximation
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section Branching
omit [CharP K p] [IsAlgClosed K]
theorem projective_embedding_zero : embed2 (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem primeFieldProjectiveEmbedding_one : embed2 (K := K) p (1 : ZMod p) = (1 : K) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem projective_embedding_infty : embed2 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def threeBranchMatrices : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_prime_projective_line : (threeBranchMatrices p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold threeBranchMatrices; congr⟩

open Classical in
theorem map_three_points : (threeBranchMatrices p).map (embed2 (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [threeBranchMatrices, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty, eq_comm]
end Branching

theorem exists_graded_sl2_filtrations {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha :
    hasAtomlessProjectiveLaws p L) (j : ℕ) :
    ∃ S : SL2GradedModel M, (∀ y, cancelsOnTriple L y → ∀ a, S.BoundedTensorSublattice (y.step a)) ∧
      (∀ i : ℤ, S.toIntegerGrading.upperTail i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toIntegerGrading.upperTail i).mapEnd (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toIntegerGrading.lowerTail i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have hZeroInftyRel : Filtration2.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    projective_embedding_zero (K := K) p ▸ hL.of_equiv2 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : Filtration2.IsOpposite (L (1 : K)) (L OnePoint.infty) :=
    primeFieldProjectiveEmbedding_one (K := K) p ▸ hL.of_equiv2 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : Filtration2.IsOpposite (L (1 : K)) (L (0 : K)) :=
    primeFieldProjectiveEmbedding_one (K := K) p ▸ projective_embedding_zero (K := K) p ▸ hL.of_equiv2 (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).extendedGroupLaw {a} = 0 := projective_embedding_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).extendedGroupLaw {a} = 0 := primeFieldProjectiveEmbedding_one (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, hGSpec⟩ := exists_grading_of_opposite hZeroInftyRel (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.upperTail (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → UnitSubobject M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := binomial_step_bounds_extend G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.localPairScore p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, bounded_images_form_sublattice⟩ := exists_grading_extension_of_complements G P anti (fun i =>
      lt i ▸ o₁.isCompl_step_of_no_atom (a₁ _))
    (fun i => ge' i ▸ o₂.isCompl_step_of_no_atom (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.exists_sl_two_representation
  refine ⟨S, fun y hy a => bounded_images_form_sublattice _ (hGSpec _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.isCellSplit_iff _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.isCellSplit_iff _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_rounded_rescale_le {L : Type*} [CompleteValuedLattice L] {x w : Filtration2 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(mass2 L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine Filtration2.dist_le_of_le_translate (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, Filtration2.step_translate]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [Filtration2.step_translate, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem zero_step_compatible (S : GradedSL2Data M) (a : ℝ) : S.BoundedTensorSublattice ((0 : TriBits M).step a) := by
  rw [Filtration2.zero_step]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (SubmoduleModel.Sub.endoMap_bot _).le, fun _ => ⟨(SubmoduleModel.Sub.endoMap_bot _).le,
      (SubmoduleModel.Sub.endoMap_bot _).le⟩⟩

theorem supportFiberLimit_three_points (S : SL2GradedModel M) (s : OnePoint (ZMod p)) :
    supportFiberLimit p ((threeBranchMatrices p).map (embed2 p)) S.pointFiltration (embed2 p s) = S.pointFiltration (embed2 p s) := by
  obtain ⟨lineWitness, line⟩ := constant_weight_formula_le_one (threeBranchMatrices p) 1 (by norm_num [card_prime_projective_line]) le_rfl
  have one : uniformLimitDensity (threeBranchMatrices p) 1 = 1 := NNReal.eq (by rw [lineWitness, card_prime_projective_line]; norm_num)
  have := S.supportFiberLimit_add_weighted p (threeBranchMatrices p) (fun _ => 0) (fun _ _ =>
      zero_step_compatible _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show limitDensity _ _ = 1 from one, show limitSlopeMap _ _ = id from line (one_pos.trans_eq one.symm),
      supportFiberLimit_zero] at this
  simpa using this

theorem supportFiberLimit_three_points_scaled (S : SL2GradedModel M) (j : ℕ) (s : OnePoint (ZMod p)) :
    supportFiberLimit p ((threeBranchMatrices p).map (embed2 p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration v) (embed2 p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration (embed2 p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := supportFiberLimit_prime_smul p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration v) (embed2 p s) (threeBranchMatrices p) j
  simp only [(frobenius_fixes_prime_points p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← supportFiberLimit_three_points p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem exists_sl_two_representation {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha :
    hasAtomlessProjectiveLaws p L) (j : ℕ) :
    ∃ S : SL2GradedModel M, (∀ y, cancelsOnTriple L y → ∀ a, S.BoundedTensorSublattice (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration (embed2 p s)) (L (embed2 p s)) ≤ 3 / 2 * √M.mass2 / p ^ j := by
  obtain ⟨S, bounded_images_form_sublattice, f₀, f₁, f₂⟩ := exists_graded_sl2_filtrations p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have hDistBound : ∀ v ∈ (threeBranchMatrices p).map (embed2 (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration v) (L v) ≤ 1 / 2 * √M.mass2 / p ^ j := fun v hVMem => by
    refine (dist_rounded_rescale_le pos fun a => ?_).trans_eq (by simp [FiniteRankModel.lattice_unitDim_eq])
    simp only [map_three_points, Finset.mem_insert, Finset.mem_singleton] at hVMem
    push_cast
    rcases hVMem with rfl | rfl | rfl
    · rw [S.projective_filtration_zero, IntegerGrading.filtration_step2, f₀]
    · rw [S.projective_filtration_one_step, f₁]
    · rw [S.projective_filtration_infty, IntegerGrading.oppositeFiltration_step, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, bounded_images_form_sublattice, fun s => ?_⟩
  rw [← supportFiberLimit_three_points_scaled, ← hL.hPreservesExtremal s, ← map_three_points p]
  refine (dist_supportFiberLimit_le p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hDistBound).trans_eq ?_)
  rw [Finset.card_map, card_prime_projective_line, nsmul_eq_mul]
  push_cast
  ring
end AuxiliaryTheory.PrimeCoordinates.FibreLawApproximation
