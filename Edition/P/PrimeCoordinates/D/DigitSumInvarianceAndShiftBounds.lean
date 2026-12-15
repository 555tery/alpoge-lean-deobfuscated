/- Reading edition
Proves invariance of digit filtration sums under invertible coordinate changes, transfers
controlled approximation to coordinate subfamilies, and bounds shifted combinations using
growth function identities.
-/

module

public import P.PrimeCoordinates.D.DigitLinearFormsAndProjectiveSteps
import P.PrimeCoordinates.P.PairedWindowLiftFibreBounds
import P.PrimeCoordinates.G.GrowthGramBoundViaShear

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem digitSum_change_basis_and_expand {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : familyPrefixPartitionSum W n (fun α => ratio_scalar_descends (g α) E) = familyPrefixPartitionSum W n E ∧
      familyPrefixPartitionSum W n E = coneSum (Finset.range n) fun i => partitionValue W fun ω α => reduce2 p i (E α ω) :=
  ⟨(same_residue_partitions_linear E hg).family_residue_sum_mem hE, family_sum_eq_low_partition_sum hE⟩
theorem exists_digitSum_opposite {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {B : SignedDigitExpansion}
    (hB : B.Is fun ω α => E α ω) : ∃ targetFiltration, Filtration2.IsOpposite (familyPrefixPartitionSum W n E) targetFiltration ∧ (InFixedPolar (familyPrefixPartitionSum W n E) ∧ B.On2 (familyPrefixPartitionSum W n E)) ∧
      (InFixedPolar targetFiltration ∧ B.On2 targetFiltration) ∧ (∀ y, B.IsAdapted W y → Filtration2.CancelsOnSteps (familyPrefixPartitionSum W n E) targetFiltration y) ∧
      ∀ i < n, ∀ y, Invariant2 (fun ω α => slotCompression p i (E α ω)) y → Filtration2.CancelsOnSteps (familyPrefixPartitionSum W n E) targetFiltration y :=
  exists_opposite_family_residue_sum hE hB
theorem chart2 {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, isAdmissibleWeight p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, Invariant2 (ratio_scalar_descends (g α) E) (x α))
    (h : ∀ α, ControlledApprox (prefixPartitionSum W (n + 1) (ratio_scalar_descends (g α) E)) (x α) (weightedDigitConeSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E))) (hp : 3 ≤ p) :
    ControlledApprox (familyPrefixPartitionSum W (n + 1) E) (coneSum Finset.univ x) (coneSum Finset.univ fun α =>
      coneSum (Finset.range (n + 1)) fun i => D.fibre_interp_indicator_eq_box_add (γ α i) (digitLinearCombination i (g α) E)) := by
  have e : ∀ α, (coneSum (Finset.range (n + 1)) fun i => D.fibre_interp_indicator_eq_box_add (γ α i) (digitLinearCombination i (g α) E)) =
      weightedDigitConeSum D (n + 1) (γ α) (digitwiseLinearCombination (g α) E) :=
    fun α => finsetBoxSum_congr fun i hi => by rw [digit_digitwiseLinearCombination _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using controlled_approx_combined_digit_sums hE hg hγ hx h hp
theorem controlledApprox_subfamily_iff {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : Invariant2 (fun ω β => E (i β) ω) x) (hy : Invariant2 (fun ω β => E (i β) ω) y) :
    ControlledApprox (familyPrefixPartitionSum W n E) x y ↔ ControlledApprox (familyPrefixPartitionSum W n (E ∘ i)) x y := by
  rw [ControlledApprox, ControlledApprox, controlled_dist_prefix_subfamily hE i hx hy]
theorem shiftedStep_norm_and_approx (h : Orthogonal2 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : isAdmissibleWeight p γ) {q y : LevelFunction W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (hStep36 : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (degree4 D η l j ϱ γ L))
    (ny : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (y L) (degree4 D η l j ϱ 0 L)) {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p ≤
        norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ ⊞₂ projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q y E₁ E₂) s ⊞₂ t • familyPrefixPartitionSum W (j + 1) ![E₁, E₂])) :=
  fibreInterp_shifted_bound hE h hγ hq hy hStep36 ny C s
theorem Good.scaled_growth_restrict_eq (h : Orthogonal2 p η l) {j : ℕ} {G : LevelFunction W j} (hG : Good D η l j G) {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ)
    {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : meet2 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hE.1
  have hPairProp : Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, hTranslateSpec⟩ := ind.symm.shearMatrix hE fun a => Equiv.addRight a
  change Uniform2 fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at hTranslateSpec
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.symmetric2.eqv g E hE]
  have fix := fun L hL => hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (E := L) hL
  rw [projected_shift_eq_of_pair eqv c hPairProp]
  obtain ⟨mem, sq, -, -, close⟩ := subcone_projection_estimates (stabilizer_fixed_closed_subcone E).1 (stabilizer_fixed_closed_subcone E).2 (ϱ • G E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω)
  have upper : norm2 (stabilizerProj E (ϱ • G E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω)) ^ 2 ≤
      norm2 (c • G E) * norm2 (stabilizerProj E (ϱ • G E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.gram_le_norm_mul_norm hPairProp h hGammaLe10 mem
      rwa [box_comm (c • _)] at this
    | zero =>
      have zero : ∀ L, Uniform2 L → G L = 0 := fun L hL => normOf_eq_zero.1 (by simpa using hG.norm_sq_eq_weighted_step_sum h hL)
      have zero' : partitionValue W (fun ω => E ω + E' ω) = 0 := by rw [← weighted_digit_sum_one (D := D) hL]; exact finsetBoxSum_empty _
      rw [zero E' h₂, zero E hE, zero', MetricCone.smul_zero2, MetricCone.smul_zero2, box_zero, inner_zero_left2, normOf_zero, zero_mul]
  have lower : norm2 (c • G E) ^ 2 ≤ pairing2 (ϱ • G E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω) (c • G E) := by
    have hSlotProp : EquivariantPolarFamily (complementDigitSum D η l j) := weighted_digit_sum_symmetric fun _ => (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1
    have hSmulFixed := (stabilizer_fixed_closed_subcone _).1.smul c _ (hSlotProp.eqv.perm_apply_eq_of_fixes_torsion hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le hGammaLe10, ← box_smul_assoc, ← box_smul_assoc, ← smul_box, ← smul_box, hG.flat E E' hPairProp]
    rw [← (hG.box_complement_and_gram_zero h hL).1, smul_box, (dist_box_and_assoc_of_indep hTranslateSpec.symm ((hG.symmetric2.outputNode _ h₂).smul ϱ)
      ((stabilizer_fixed_closed_subcone _).1.smul ϱ _ (fix _ h₂)) ((stabilizer_fixed_closed_subcone _).1.smul c _ (fix _ hL)) hSmulFixed).2, box_comm (ϱ • _), flat, inner_comm]
    have pos : ∀ u, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (c • G E) u := fun u hu => by
      rw [inner_smul_left2]
      exact mul_nonneg c.2 (gram_nonneg_of_le_self hG.symmetric2 hG.flat hE hu)
    have e₁ := inner_box_left_of_compatible (c • G E) (c • G E ⊞₂ ϱ • G E') (c • complementDigitSum D η l j fun ω => E ω + E' ω)
    have e₂ := inner_box_left_of_compatible (c • G E) (c • G E) (ϱ • G E')
    rw [inner_self] at e₂
    linarith [pos _ (hSmulFixed.fixed_by_finite_coord_stabilizer hL.1), pos _ (((stabilizer_fixed_closed_subcone _).1.smul ϱ _ (fix _ h₂)).fixed_by_finite_coord_stabilizer h₂.1)]
  have := close _ ((stabilizer_fixed_closed_subcone E).1.smul c _ (fix E hE))
  rw [stabilizerProj] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (norm2 (c • G E) - norm2 (proj {y | Invariant2 E y} (ϱ • G E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω)))]
theorem Good.scaled_shift_eq_successor (h : Orthogonal2 p η l) {j : ℕ} {G : LevelFunction W j} (hG : Good D η l j G) {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ)
    {E : SampleDomain → ZMod (p ^ (j + 1))} {E' : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E (c • partitionValue W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • prependDigit G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  have split : Uniform2 (pair2 (slotCompression p 0 ∘ E) (down3 p j ∘ E)) :=
    h₁.comp (uniform_fibers_equiv (Equiv.ofBijective _ (digit_zero_down_bijective j)))
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 split
  have back : determinedBy E (pair2 (slotCompression p 0 ∘ E) (down3 p j ∘ E)) := fun _ _ e => (digit_zero_down_bijective j).1 e
  have hPairDependsOnE : determinedBy (pair2 (slotCompression p 0 ∘ E) (down3 p j ∘ E)) E := fun _ _ e => by simp [e]
  have hSlotIndepPair : Indep (slotCompression p 0 ∘ E) (pair2 E' (down3 p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) hPairDependsOnE).box_assoc2 ind).2
  have hIndFirst : Indep (down3 p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (hIndFirst.shearMatrix u₁ fun a => Equiv.addRight a).1
  change Uniform2 fun ω => (down3 p j ∘ E) ω + E' ω at hL
  have low : determinedBy (fun ω => (down3 p j ∘ E) ω + E' ω) (pair2 E' (down3 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hPartitionDecomp : partitionValue W (fun ω => E ω + up p j (E' ω)) = partitionValue W (slotCompression p 0 ∘ E) ⊞₂ partitionValue W fun ω => (down3 p j ∘ E) ω + E' ω := by
    rw [← (partitionElement_pair_of_indep (hSlotIndepPair.mono (fun _ _ e => e) low)).1]
    refine partitionElement_eq_of_refines (fun ω ω' e => (digit_zero_down_bijective j).1 ?_) fun ω ω' e => ?_
    · simp only [down_and_digit_zero_add_up]
      exact e
    · have := congrArg (fun a => (slotCompression p 0 a, down3 p j a)) e
      simp only [down_and_digit_zero_add_up] at this
      exact this
  have n₀ := (polar_partitionElement (W := W) u₀.1).smul c
  have f₀ := (stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer (W := W) u₀.1)
  have fL := (stabilizer_fixed_closed_subcone _).1.smul c _ ((partitionElement_fixedByStabilizer (W := W) hL.1).mono low)
  have hPairSmulFixed := (stabilizer_fixed_closed_subcone (pair2 E' (down3 p j ∘ E))).1.smul ϱ _ ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.symmetric2.eqv g E hE]
  rw [hPartitionDecomp, smul_box, ← (dist_box_and_assoc_of_indep hSlotIndepPair n₀ f₀ fL hPairSmulFixed).2, stabilizer_proj_eq_of_mutual_dep back hPairDependsOnE,
    pair_proj_box_of_indep hSlotIndepPair (fun _ _ => congrArg Prod.snd) n₀ f₀ ((stabilizer_fixed_closed_subcone _).1.box _ fL _ hPairSmulFixed), box_comm _ (ϱ • _),
    ← projected_shift_eq_of_pair eqv c (nondegenerate_pair_iff.2 ⟨u₁, h₂, hIndFirst⟩), hG.scaled_growth_restrict_eq h hGammaLe10 u₁, prependDigit, smul_box]

end AuxiliaryTheory.PrimeCoordinates
