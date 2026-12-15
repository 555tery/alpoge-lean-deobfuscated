/- Reading edition
Combines coordinatewise controlled approximations using stabilizer invariance and prefix
partitions to compare weighted digit sums under invertible matrix transformations.
-/

module

public import P.PrimeCoordinates.D.DigitPartitionConesAndOppositeFiltrations
public import P.PrimeCoordinates.C.ControlledApproximationEquivalence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Products
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, SampleDomain → Γ α} {x y V : σ → W.M.F}
theorem box_sum_add_smul_box_sum (h : mutuallyIndep Z) (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α)) (hV : ∀ α, InFixedPolar (V α) ∧ Invariant2 (Z α) (V α))
    (hs : ∀ α, InFixedPolar (x α ⊞₂ V α)) (t : ℝ≥0) :
    coneSum Finset.univ x ⊞₂ t • coneSum Finset.univ V = coneSum Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := exists_nondegenerate_indep Unit (Loc.stack h.1)
  rw [smul_finset_box_sum2]
  refine (indep_sum_with_extra_factor h ind.symm (fun α => (flat_subcone_two_generators (x α) (V α)).toClosedCone) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (stabilizer_fixed_closed_subcone Z').1.zero (stabilizer_fixed_closed_subcone Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨polar_weighted_box (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.gram_eq_zero_of_finite_support ((hx α).2.finitely_supported (h.1 α)) hu,
      (hV α).1.gram_eq_zero_of_finite_support ((hV α).2.finitely_supported (h.1 α)) hu⟩) a b,
    (stabilizer_fixed_closed_subcone _).1.box _ ((stabilizer_fixed_closed_subcone _).1.smul a _ (hx α).2) _ ((stabilizer_fixed_closed_subcone _).1.smul b _ (hV α).2)⟩

theorem controlled_approx_box_sum (h : mutuallyIndep Z) (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α)) (hy : ∀ α, InFixedPolar (y α) ∧ Invariant2 (Z α) (y α))
    (hV : ∀ α, InFixedPolar (V α) ∧ Invariant2 (Z α) (V α)) (hBoxXPolar : ∀ α, InFixedPolar (x α ⊞₂ V α)) (hBoxYPolar : ∀ α, InFixedPolar (y α ⊞₂ V α))
    (controlled_approx_of_same_point : ∀ α, ControlledApprox (V α) (x α) (y α)) : ControlledApprox (coneSum Finset.univ V) (coneSum Finset.univ x) (coneSum Finset.univ y) := by
  refine controlledApprox_iff_tendsto.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => controlledApprox_iff_tendsto.1 (controlled_approx_of_same_point α)))
  rw [box_sum_add_smul_box_sum h hx hV hBoxXPolar, box_sum_add_smul_box_sum h hy hV hBoxYPolar]
  exact dist_finset_box_sum_le_sum_dist _ _ _

theorem controlled_dist_add_independent {Δ Θ : Type} {Y : SampleDomain → Δ} {Y' : SampleDomain → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : InFixedPolar V)
    (hV : Invariant2 Y V) (hFiltrationRelation : Invariant2 Y' Ξ) (hx : Invariant2 Y' x) (hy : Invariant2 Y' y) : asymptoticDist (V ⊞₂ Ξ) x y = asymptoticDist Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (stabilizer_fixed_closed_subcone Y).1.smul t _ hV
  have hFiltrationRelation := (stabilizer_fixed_closed_subcone Y').1.smul t _ hFiltrationRelation
  have split : ∀ z : W.M.F, Invariant2 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_box, box_comm z, box_comm z, (dist_box_and_assoc_of_indep h hN hV hFiltrationRelation hz).2]
  rw [split x hx, split y hy, (dist_box_and_assoc_of_indep h hN hV ((stabilizer_fixed_closed_subcone Y').1.box _ hx _ hFiltrationRelation) ((stabilizer_fixed_closed_subcone Y').1.box _ hy _ hFiltrationRelation)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem prefix_sum_fixed_polar_and_stabilized {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : InFixedPolar (prefixPartitionSum W n E) ∧ Invariant2 E (prefixPartitionSum W n E) := by
  obtain ⟨E', -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  exact (digit_sums_opposite_and_cancel (D := D) hE hB).2.1

theorem controlled_dist_prefix_subfamily {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : Invariant2 (fun ω β => E (i β) ω) x) (hy : Invariant2 (fun ω β => E (i β) ω) y) :
    asymptoticDist (familyPrefixPartitionSum W n E) x y = asymptoticDist (familyPrefixPartitionSum W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_flat_subcone D hE
  have residue_partition_sum_mem := fun α => prefix_sum_fixed_polar_and_stabilized (W := W) ((nondegenerate_family_iff.1 hE).1 α)
  have split : familyPrefixPartitionSum W n E = (coneSum (Finset.univ.map i)ᶜ fun α => prefixPartitionSum W n (E α)) ⊞₂ familyPrefixPartitionSum W n (E ∘ i) := by
    rw [familyPrefixPartitionSum, familyPrefixPartitionSum, ← Finset.union_compl (Finset.univ.map i), h.flat.cone_sum_union disjoint_compl_right fun α _ => h.residue_partition_sum_mem α,
      h.flat.cone_sum_map i fun β _ => h.residue_partition_sum_mem _, box_comm]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    indep_of_complementary_coordinates hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact controlled_dist_add_independent ind (h.outputNode _ (h.flat.finsetBoxSum_mem fun α _ => h.residue_partition_sum_mem α))
    ((stabilizer_fixed_closed_subcone _).1.coneSum fun α hα => (residue_partition_sum_mem α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((stabilizer_fixed_closed_subcone _).1.coneSum fun β _ => (residue_partition_sum_mem (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem finsetBoxSum_split {E L : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) (hL : SameResiduePartitions E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, isAdmissibleWeight p (γ α i)) (t : ℝ≥0) :
    (coneSum Finset.univ fun α => weightedDigitConeSum D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • familyPrefixPartitionSum W n E =
      coneSum Finset.univ fun α => coneSum (Finset.range n) fun i =>
        D.fibre_interp_indicator_eq_box_add (γ α i) (slotCompression p i ∘ L α) ⊞₂ t • partitionValue W (lowResidues i E) := by
  obtain ⟨𝒦, h⟩ := exists_digit_flat_subcone D (hL.exists_uniform_multiplier_of_lifts hE)
  have low : ∀ i ∈ Finset.range n, t • partitionValue W (lowResidues i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.low_partition_eq (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← cone_sum_const, family_sum_eq_low_partition_sum hE, smul_finset_box_sum2,
    ← h.flat.finsetBoxSum_box (fun α _ => h.weightedDigitConeSum (hγ α) α) fun _ _ => h.flat.finsetBoxSum_mem low]
  exact finsetBoxSum_congr fun α _ => (h.flat.finsetBoxSum_box (fun i hi => h.fibre_interp_indicator_eq_box_add (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem controlled_approx_matrix_digit_sums {E : σ → SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, isAdmissibleWeight p (γ α i)) :
    ControlledApprox (familyPrefixPartitionSum W (n + 1) E) (coneSum Finset.univ fun α => weightedDigitConeSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E))
      (coneSum Finset.univ fun α => weightedDigitConeSum D (n + 1) (γ α) (digitwiseLinearCombination (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have hEAux := same_residue_partitions_digitwise E hg
  refine controlled_approx_of_translate_eq (t := Fintype.card σ * t) ?_
  rw [finsetBoxSum_split hE (same_residue_partitions_linear E hg) hγ, finsetBoxSum_split hE hEAux hγ]
  refine finsetBoxSum_congr fun α _ => finsetBoxSum_congr fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := exists_digit_sum_mul_carry hi (g α)
  have ind : Indep (slotCompression p i ∘ digitwiseLinearCombination (g α) E) (lowResidues i E) := (indep_lowResidues_highDigits (hEAux.exists_uniform_multiplier_of_lifts hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((hEAux i hi.le ω ω').2 (congrFun e))
  rw [← shift_eq_of_le_partition (D.eqv _ (hγ α i)) (D.le_partition (hγ α i) (ht α i hi))
    ((nondegenerate_family_iff.1 (nondegenerate_digit_family (hEAux.exists_uniform_multiplier_of_lifts hE))).1 (α, ⟨i, hi⟩)) ind κ, digit_digitwiseLinearCombination _ _ hi]
  exact congrArg (fun e => D.fibre_interp_indicator_eq_box_add (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem controlled_approx_combined_digit_sums {E : σ → SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, isAdmissibleWeight p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, Invariant2 (ratio_scalar_descends (g α) E) (x α))
    (h : ∀ α, ControlledApprox (prefixPartitionSum W (n + 1) (ratio_scalar_descends (g α) E)) (x α) (weightedDigitConeSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E))) (hp : 3 ≤ p) :
    ControlledApprox (familyPrefixPartitionSum W (n + 1) E) (coneSum Finset.univ x)
      (coneSum Finset.univ fun α => weightedDigitConeSum D (n + 1) (γ α) (digitwiseLinearCombination (g α) E)) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, ind⟩ := nondegenerate_family_iff.1 ((same_residue_partitions_linear E hg).exists_uniform_multiplier_of_lifts hE)
  have hPointwise := fun α => ((h α).slotCompression (exists_uniform_multiplier_of_lifts α) hp (hγ α)).1
  have ny := fun α => ((ControlledApprox.refl2 _ (weightedDigitConeSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E))).slotCompression (exists_uniform_multiplier_of_lifts α) hp (hγ α)).1
  have := controlled_approx_box_sum ind (fun α => ⟨by simpa using hPointwise α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (weighted_digit_sum_symmetric (hγ α)).eqv.perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts α)⟩) (fun α => prefix_sum_fixed_polar_and_stabilized (exists_uniform_multiplier_of_lifts α))
    (fun α => by simpa using hPointwise α 1) (fun α => by simpa using ny α 1) h
  refine ControlledApprox.trans ?_ (controlled_approx_matrix_digit_sums hE hg hγ)
  rwa [← (same_residue_partitions_linear E hg).family_residue_sum_mem hE]

end AuxiliaryTheory.PrimeCoordinates
