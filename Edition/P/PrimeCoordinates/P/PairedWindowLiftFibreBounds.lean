/- Reading edition
Splits admissible weights into window and complement digit parts, computes the norm of the
paired window lift as 2j·variance, and bounds fibre interpolations of shifted steps by
these contributions.
-/

module

public import P.PrimeCoordinates.S.ShearCombinationsOfDigitPairs
public import P.PrimeCoordinates.C.ControlledFiberInterpolationNorm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l : ℝ}

theorem windowIndicator_eq_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  by_cases h : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, h]
theorem complement_window_admissible (η l : ℝ) : isAdmissibleWeight p (1 - windowIndicator η l) := (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1
omit [Fact p.Prime] in
theorem isAdmissibleWeight.ite2 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : isAdmissibleWeight p γ) (c : Prop) [Decidable c] :
    isAdmissibleWeight p (if c then γ else 0) := by
  split_ifs
  exacts [h, isAdmissibleWeight.const 0]
private def lowWindowWeights (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then windowIndicator η l else 0
private def splitWeights (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ * windowIndicator η l else 0
private theorem lowWindowWeights_admissible (j i : ℕ) : isAdmissibleWeight p (lowWindowWeights η l j i) := (window_indicator_admissible η l).ite2 _
private theorem splitWeights_admissible {γ} (hγ : isAdmissibleWeight p γ) (j i : ℕ) : isAdmissibleWeight p (splitWeights η l j γ i) :=
  ((hγ.mul (complement_window_admissible η l)).ite2 _).add ((hγ.mul (window_indicator_admissible η l)).ite2 _)
private theorem transitionWeights_eq (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    transitionWeights η l j ϱ γ = splitWeights η l j γ + ϱ • lowWindowWeights η l j := by
  funext i
  simp only [transitionWeights, splitWeights, lowWindowWeights, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem transitionWeights_zero (j : ℕ) (ϱ : ℝ≥0) : transitionWeights η l j ϱ 0 = ϱ • lowWindowWeights η l j := by
  funext i
  simp [transitionWeights_eq, splitWeights]
private theorem low_mul_split_eq_zero (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : lowWindowWeights η l j i μ * splitWeights η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [lowWindowWeights, splitWeights, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [lowWindowWeights, h.not_gt]
private theorem low_add_complement_eq_one (j : ℕ) : (lowWindowWeights η l j + fun i => 1 - lowWindowWeights η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [lowWindowWeights]
  split_ifs
  · rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem weightedDigitSum_single {n k : ℕ} (hk : k < n) {L : SampleDomain → ZMod (p ^ n)} (hL : Uniform2 L) (γ : ℝ → ℝ≥0) :
    weightedDigitConeSum D n (fun i => if i = k then γ else 0) L = D.fibre_interp_indicator_eq_box_add γ (slotCompression p k ∘ L) := by
  have := (flat_subcone_two_generators (D.fibre_interp_indicator_eq_box_add γ (slotCompression p k ∘ L)) 0).finsetBoxSum_eq_single
    (u := fun i => D.fibre_interp_indicator_eq_box_add (if i = k then γ else 0) (slotCompression p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.topPath (hL.comp (balanced_digit (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂))
private def projectiveDigitLift (D : WeightedSupportSystem W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := weightedDigitConeSum D _ (splitWeights η l j γ) (shearCombination E₁ E₂ v)
include hE

private theorem projectiveDigitLift_eq {γ} (hγ : isAdmissibleWeight p γ) (v) : projectiveDigitLift D η l γ E₁ E₂ v =
    D.fibre_interp_indicator_eq_box_add (γ * (1 - windowIndicator η l)) (projectiveForm (slotCompression p 0 ∘ E₁) (slotCompression p 0 ∘ E₂) v) ⊞₂
      D.fibre_interp_indicator_eq_box_add (γ * windowIndicator η l) (projectiveForm (slotCompression p j ∘ E₁) (slotCompression p j ∘ E₂) v) := by
  have hFirstNondeg := (nondegenerate_pair_iff.1 (nondegenerate_shear_pair v hE)).1
  rw [projectiveDigitLift, splitWeights, (weighted_digit_sum_linear_and_gram (fun _ => (hγ.mul (complement_window_admissible η l)).ite2 _)
    (fun _ => (hγ.mul (window_indicator_admissible η l)).ite2 _) 0 hFirstNondeg).1, weightedDigitSum_single j.succ_pos hFirstNondeg,
    weightedDigitSum_single j.lt_succ_self hFirstNondeg, digit_shearCombination _ _ _ j.succ_pos, digit_shearCombination _ _ _ j.lt_succ_self]

private theorem pairedWindowLift_eq_box (v) : pairedWindowLift D η l j E₁ E₂ =
    weightedDigitConeSum D _ (lowWindowWeights η l j) (shearCombination E₁ E₂ v) ⊞₂ weightedDigitConeSum D _ (lowWindowWeights η l j) (projectiveCompanion E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hE
  rw [digitSum_shear_box v hE (lowWindowWeights_admissible j), pairedWindowLift, windowDigitSum, weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) h₁,
    weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) h₂]
  rfl

private theorem exists_opposite_window {γ} (hγ : isAdmissibleWeight p γ) : ∃ V', Filtration2.IsOpposite (pairedWindowLift D η l j E₁ E₂) V' ∧
    (InFixedPolar (pairedWindowLift D η l j E₁ E₂) ∧ FinitelySupported (pairedWindowLift D η l j E₁ E₂)) ∧ (InFixedPolar V' ∧ FinitelySupported V') ∧
    ∀ v, Filtration2.CancelsOnSteps (pairedWindowLift D η l j E₁ E₂) V' (projectiveDigitLift D η l γ E₁ E₂ v) ∧
      pairing2 (pairedWindowLift D η l j E₁ E₂) (projectiveDigitLift D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  have low := lowWindowWeights_admissible (p := p) (η := η) (l := l) j
  have compl : ∀ i, isAdmissibleWeight p (1 - lowWindowWeights η l j i) := fun i => (isAdmissibleWeight.const 1).sub2 (low i).1
  choose 𝒦 hClosed16 using fun v => exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shear_pair v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, InFixedPolar z ∧ B.On2 z := fun v z hz => ⟨(hClosed16 v).outputNode z hz, (((hClosed16 v).fix z hz).mono
    (Z' := pair2 E₁ E₂) fun ω ω' e => ((shear_preserves_digits E₁ E₂ v).nsmul_eq_zero_of_mem_kernel ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have hWeightedPairMem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (δ i)) → ∀ v, weightedDigitConeSum D _ δ E₁ ⊞₂ weightedDigitConeSum D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← digitSum_shear_box v hE hδ]
      exact (hClosed16 v).flat.box _ ((hClosed16 v).digitFlat_mem_pair hδ).1 _ ((hClosed16 v).digitFlat_mem_pair hδ).2
  have hWindowLiftEq : pairedWindowLift D η l j E₁ E₂ = _ := (pairedWindowLift_eq_box hE OnePoint.infty).trans (digitSum_shear_box _ hE low)
  have hWindowLiftMem : ∀ v, pairedWindowLift D η l j E₁ E₂ ∈ 𝒦 v := fun v => hWindowLiftEq ▸ hWeightedPairMem low v
  have sum : pairedWindowLift D η l j E₁ E₂ ⊞₂ (weightedDigitConeSum D _ (fun i => 1 - lowWindowWeights η l j i) E₁ ⊞₂
      weightedDigitConeSum D _ (fun i => 1 - lowWindowWeights η l j i) E₂) = B.top W := by
    obtain ⟨targetSet, h₀⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 hE)
    rw [hWindowLiftEq, h₀.flat.box_box_comm2 (h₀.digitFlat_mem_pair low).1 (h₀.digitFlat_mem_pair low).2 (h₀.digitFlat_mem_pair compl).1
      (h₀.digitFlat_mem_pair compl).2,
      hB.top, (partitionElement_pair_of_indep h₁₂).1, ← weighted_digit_sum_one (D := D) h₁, ← weighted_digit_sum_one (D := D) h₂, ← low_add_complement_eq_one (η := η) (l := l),
      (weighted_digit_sum_linear_and_gram low compl 0 h₁).1, (weighted_digit_sum_linear_and_gram low compl 0 h₂).1]
  obtain ⟨of_equiv2, outputNode, hComposeSpec, hComposeSum⟩ := composeLeft (on _ _ (hWindowLiftMem OnePoint.infty)) (on _ _ (hWeightedPairMem compl OnePoint.infty)) sum
  refine ⟨_, of_equiv2, (on _ _ (hWindowLiftMem OnePoint.infty)).imp_right SignedDigitExpansion.On2.finitely_supported, ⟨outputNode, hComposeSpec.finitely_supported⟩, fun v => ⟨?_, ?_⟩⟩
  · have hDigitLiftMem : projectiveDigitLift D η l γ E₁ E₂ v ∈ 𝒦 v := (hClosed16 v).weightedDigitConeSum (splitWeights_admissible hγ j) 0
    rw [hComposeSum _ (on v _ hDigitLiftMem).2, ← sum, (hClosed16 v).flat.add _ (hWindowLiftMem v) _ (hWeightedPairMem compl v) _ hDigitLiftMem]
  · obtain ⟨u₁, secondVolume, u₁₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear_pair v hE)
    have zero : ∀ i μ, (lowWindowWeights η l j i μ * splitWeights η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast low_mul_split_eq_zero j γ i μ
    rw [pairedWindowLift_eq_box hE v, inner_comm, projectiveDigitLift, (hClosed16 v).flat.add _ ((hClosed16 v).digitFlat_mem_pair low).1 _ ((hClosed16 v).digitFlat_mem_pair low).2 _
      ((hClosed16 v).digitFlat_mem_pair (splitWeights_admissible hγ j)).1, inner_comm]
    refine (congrArg₂ (· + ·) (weighted_digit_sum_linear_and_gram low (splitWeights_admissible hγ j) 0 u₁).2.2 (gram_eq_zero_of_indep u₁₂
      ((weighted_digit_sum_symmetric (splitWeights_admissible hγ j)).outputNode _ u₁) ((weighted_digit_sum_symmetric (splitWeights_admissible hγ j)).eqv.perm_apply_eq_of_fixes_torsion u₁)
      ((weighted_digit_sum_symmetric low).eqv.perm_apply_eq_of_fixes_torsion secondVolume))).trans ?_
    simp [zero]

private theorem norm_sq_pairedWindowLift (h : Orthogonal2 p η l) : norm2 (pairedWindowLift D η l j E₁ E₂) ^ 2 = 2 * (j * dyadicScale η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  have low := lowWindowWeights_admissible (p := p) (η := η) (l := l) j
  have sq : ∀ L, Uniform2 L → norm2 (weightedDigitConeSum D (j + 1) (lowWindowWeights η l j) L) ^ 2 = j * dyadicScale η := fun L hL => by
    simpa [degree4, transitionWeights_zero, inner_self] using
      gram_transition_digit_sums (D := D) h (ϱ := 1) (secondWeight := 1) (γ := 0) (γ' := 0) (isAdmissibleWeight.const 0) (isAdmissibleWeight.const 0) hL
  rw [pairedWindowLift_eq_box hE OnePoint.infty, digitSum_shear_box _ hE low, normOf_box_sq, sq _ h₁, sq _ h₂,
    gram_eq_zero_of_indep h₁₂ ((weighted_digit_sum_symmetric low).outputNode _ h₁) ((weighted_digit_sum_symmetric low).eqv.perm_apply_eq_of_fixes_torsion h₁) ((weighted_digit_sum_symmetric low).eqv.perm_apply_eq_of_fixes_torsion h₂)]
  ring

private theorem fibreInterp_digitLift {γ} (hγ : isAdmissibleWeight p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p C (projectiveDigitLift D η l γ E₁ E₂) s = projectiveEndpointSupport D η l j γ C E₁ E₂ s ∧ InFixedPolar (projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
      norm2 (projectiveEndpointSupport D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (window_indicator_admissible η l)
  have hC := hγ.mul (complement_window_admissible η l)
  have first := nondegenerate_digit_pair hE j.succ_pos
  have last := nondegenerate_digit_pair hE j.lt_succ_self
  rw [projective_op_congr (fun v _ => projectiveDigitLift_eq hE hγ v), projectiveEndpointSupport]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - windowIndicator η l) + γ * windowIndicator η l = γ := funext fun μ => by
      rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e]
    rw [← fibreInterp_add_disjoint D first hC C s hA fun μ => by rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e],
      projective_op_congr fun v _ => (D.add hC hA (nondegenerate_pair_iff.1 (nondegenerate_shear first v).1).1).symm, sum]
    exact ⟨rfl, fibreInterp_fixed_polar D first hγ C s, norm_sq_fibreInterp D first hγ C s⟩
  · have ind : Indep (pair2 (slotCompression p 0 ∘ E₁) (slotCompression p 0 ∘ E₂)) (pair2 (slotCompression p j ∘ E₁) (slotCompression p j ∘ E₂)) :=
      indep_of_complementary_coordinates (nondegenerate_digit_family (nondegenerate_fin_two_iff_pair.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have outputNode := fibreInterp_fixed_polar D first hC C s
    have fix := fibreInterp_fixed D first hC C s
    have fix' := fibreInterp_fixed D last hA C s
    obtain ⟨hChoiceSpec, int, -⟩ := (exists_projective_norm_integrand C).choose_spec
    refine ⟨D.projective_box_split_orthogonal first ind hC C _ (fun v _ => weightedSupport_fixed D last hA v) s,
      (invariantPart_and_polar_box_of_indep ind outputNode fix fix').2 (fibreInterp_fixed_polar D last hA C s), ?_⟩
    rw [normOf_box_sq, gram_eq_zero_of_indep ind outputNode fix fix', norm_sq_fibreInterp D first hC, norm_sq_fibreInterp D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.measure_finite_support_mass.1 D.measure_finite_support_mass.2.1) (int _ hA _ D.measure_finite_support_mass.1 D.measure_finite_support_mass.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e, hChoiceSpec]

theorem fibreInterp_shifted_bound (h : Orthogonal2 p η l) {ϱ : ℝ≥0} {γ} (hγ : isAdmissibleWeight p γ) {q y : LevelFunction W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (hStep36 : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (degree4 D η l j ϱ γ L))
    (ny : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (y L) (degree4 D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p ≤
        norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ ⊞₂ projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q y E₁ E₂) s ⊞₂ t • familyPrefixPartitionSum W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.hScaledBound8
  have low := lowWindowWeights_admissible (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := exists_nondegenerate_indep Unit (nondegenerate_fin_two_iff_pair.2 hE).1
  obtain ⟨B, hB, -⟩ := (nondegenerate_fin_two_iff_pair.2 hE).exists_representative_of_blocks ind.symm
  obtain ⟨stepLevel, of_equiv2, hFamilyValid, hFamilyPrime, -, keep⟩ := exists_opposite_family_residue_sum (W := W) (nondegenerate_fin_two_iff_pair.2 hE) hB
  obtain ⟨V', hOpposite2, hWindowSpec, hWindowBound, shifted_step_split_sum_cell⟩ := exists_opposite_window (D := D) (η := η) (l := l) hE hγ
  obtain ⟨equivMap, outputNode, hModelProp⟩ := fibreInterp_digitLift (D := D) (η := η) (l := l) hE hγ C s
  have hShiftedStepSpec : ∀ v ∈ C, ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (component2 q y E₁ E₂ v)
      (projectiveDigitLift D η l γ E₁ E₂ v ⊞₂ ϱ • pairedWindowLift D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, secondVolume, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear hE v).1
    obtain ⟨w₁, w₂, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear_pair v hE)
    obtain ⟨𝒦, hClosed16⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shear_pair v hE))
    have := controlled_box_shear v hE hp (transition_weights_admissible hγ) (transition_weights_admissible (γ := 0) (isAdmissibleWeight.const 0)) (hq.perm_apply_eq_of_fixes_torsion u₁) (hy.perm_apply_eq_of_fixes_torsion secondVolume)
      (hStep36 _ u₁) (ny _ secondVolume)
    rw [transitionWeights_eq, transitionWeights_zero,
      (weighted_digit_sum_linear_and_gram (γ' := ϱ • lowWindowWeights η l j) (splitWeights_admissible hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (weighted_digit_sum_linear_and_gram low low ϱ w₁).2.1, (weighted_digit_sum_linear_and_gram low low ϱ w₂).2.1] at this
    rwa [pairedWindowLift_eq_box hE v, smul_box, ← hClosed16.flat.box_assoc2 (x := projectiveDigitLift D η l γ E₁ E₂ v) (hClosed16.digitFlat_mem_pair (splitWeights_admissible hγ j)).1
      (hClosed16.flat.smul ϱ _ (hClosed16.digitFlat_mem_pair low).1) (hClosed16.flat.smul ϱ _ (hClosed16.digitFlat_mem_pair low).2)]
  have cone := (isFibreClosedCone_cancels W.mass of_equiv2).cone
  have hLiftSumFiltration : ∀ v ∈ C, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) stepLevel (projectiveDigitLift D η l γ E₁ E₂ v ⊞₂ ϱ • pairedWindowLift D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, determinedBy (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) fun ω α => slotCompression p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (δ i)) → ∀ v, weightedDigitConeSum D _ δ (shearCombination E₁ E₂ v) ∈
        {x | Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) stepLevel x} := fun hδ v => cone.coneSum fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [digit_shearCombination _ _ _ hi]
      exact keep i hi _ ((weightedSupport_fixed D (nondegenerate_digit_pair hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (splitWeights_admissible hγ j) v) _ (cone.smul _ _ ?_)
    rw [pairedWindowLift_eq_box hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.coneSum fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).perm_apply_eq_of_fixes_torsion ((nondegenerate_pair_iff.1 hE).1.comp (balanced_digit (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : fibreInterp p C (fun v => projectiveDigitLift D η l γ E₁ E₂ v ⊞₂ ϱ • pairedWindowLift D η l j E₁ E₂) s =
      projectiveEndpointSupport D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ := by
    rw [fibre_interp_add_const_smul hOpposite2 fun v _ => (shifted_step_split_sum_cell v).1, equivMap]
  have sq : norm2 (projectiveEndpointSupport D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p := by
    have hWindowPairingZero : pairing2 (projectiveEndpointSupport D η l j γ C E₁ E₂ s) (pairedWindowLift D η l j E₁ E₂) = 0 := by
      rw [← equivMap, inner_comm, gram_fibre_interp_eq_sum hOpposite2 fun v _ => (shifted_step_split_sum_cell v).1]
      exact Finset.sum_eq_zero fun v _ => (shifted_step_split_sum_cell v).2
    rw [normOf_box_sq, inner_smul_right2, hWindowPairingZero, hModelProp, normOf_smul, mul_pow, norm_sq_pairedWindowLift hE h, D.measure_eq_canonical hp]
    push_cast
    ring
  obtain ⟨le, hCellSpec⟩ := fibre_interp_norm_le_and_control of_equiv2 C hLiftSumFiltration hShiftedStepSpec s
  have hAdm := fibre_interp_cancels_on_steps of_equiv2 hLiftSumFiltration s
  rw [eq] at le hCellSpec hAdm
  rw [← sq, box_comm (_ • _)]
  refine ⟨pow_le_pow_left₀ (normOf_nonneg _) le 2, fun ge h3 hs => ?_⟩
  have hNormEstimate := hCellSpec ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 ge) h3 hs
  refine ⟨hNormEstimate, hNormEstimate.outputNode of_equiv2 hAdm (polar_box_smul_opposites hOpposite2 hWindowSpec hWindowBound outputNode (equivMap ▸ fibre_interp_cancels_on_steps hOpposite2 (fun v _ => (shifted_step_split_sum_cell v).1) s) _).1
    fun u hu => ?_⟩
  exact (cancellation_and_gram_of_invariant of_equiv2 (hFamilyValid.imp_right SignedDigitExpansion.On2.finitely_supported) (hFamilyPrime.imp_right SignedDigitExpansion.On2.finitely_supported) hu).imp_right And.left

end AuxiliaryTheory.PrimeCoordinates
