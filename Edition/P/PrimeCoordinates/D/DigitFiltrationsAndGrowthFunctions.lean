/- Reading edition
Defines growth functions using weighted base-p digits and proves symmetry, Gram
identities, controlled approximation bounds, and compatibility between successive digit
levels.
-/

module

public import P.PrimeCoordinates.G.GaussianMomentsOfWeightedSupportSums
public import P.PrimeCoordinates.E.EquivariantWeightCutsAndProjections
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

abbrev LevelFunction (W : ResidueClosureModel p) (j : ℕ) : Type := (SampleDomain → ZMod (p ^ j)) → W.M.F
def prefixPartitionSum (W : ResidueClosureModel p) (j : ℕ) : LevelFunction W j := fun E => coneSum (Finset.range j) fun i => partitionValue W (reduce2 p i ∘ E)
def oppositeDigitSum (W : ResidueClosureModel p) (j : ℕ) (B : SignedDigitExpansion) : LevelFunction W j := fun E =>
  coneSum (Finset.range j) fun i => partitionValue W (fun ω => (E ω).val / p ^ i) ⊞₂ B.neg2 W
def weightedDigitConeSum (D : WeightedSupportSystem W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : LevelFunction W j := fun E =>
  coneSum (Finset.range j) fun i => D.fibre_interp_indicator_eq_box_add (γ i) (slotCompression p i ∘ E)
abbrev LevelFunction.up {j : ℕ} (n : ℕ) (x : LevelFunction W j) : LevelFunction W n := fun E => x (reduce2 p j ∘ E)
def prependDigit {j : ℕ} (G : LevelFunction W j) : LevelFunction W (j + 1) := fun L => partitionValue W (slotCompression p 0 ∘ L) ⊞₂ G (down3 p j ∘ L)
variable (D : WeightedSupportSystem W) (η l : ℝ)
def windowDigitSum (j : ℕ) : LevelFunction W j := weightedDigitConeSum D j fun _ => windowIndicator η l
def complementDigitSum (j : ℕ) : LevelFunction W j := weightedDigitConeSum D j fun _ => 1 - windowIndicator η l
def tailComplementSum (j : ℕ) : LevelFunction W (j + 1) := fun L => complementDigitSum D η l j (down3 p j ∘ L)
def transitionWeights (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • windowIndicator η l else 0) + (if i = 0 then γ * (1 - windowIndicator η l) else 0) + if i = j then γ * windowIndicator η l else 0
def degree4 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : LevelFunction W (j + 1) := weightedDigitConeSum D (j + 1) (transitionWeights η l j ϱ γ)

structure Good (j : ℕ) (G : LevelFunction W j) : Prop where
  symmetric2 : EquivariantPolarFamily G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, Uniform2 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  controlled_approx_of_same_point : ∀ E, Uniform2 E → ControlledApprox (prefixPartitionSum W j E) (G E) (windowDigitSum D η l j E)
  mass : ∀ E, Uniform2 E → pairing2 (partitionValue W E) (G E) = j * dyadicScale η
  up_le : Le (G.up (j + 1)) (prependDigit G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open DigitPartitionGeometry
private theorem range_subset_of_mem_range {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem weighted_support_fixed_by_digit {j i : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight p γ) : Invariant2 (slotCompression p i ∘ E) (D.fibre_interp_indicator_eq_box_add γ (slotCompression p i ∘ E)) := (D.eqv γ hγ).perm_apply_eq_of_fixes_torsion (nondegenerate_slot_pair hE hi)
omit [W.IsDense] in
private theorem prefix_partition_sum_fixed {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : Invariant2 E (prefixPartitionSum W j E) :=
  (stabilizer_fixed_closed_subcone E).1.coneSum fun _ _ => (partitionElement_fixedByStabilizer (hE.1.comp _)).mono (determined_comp _ E)

theorem digit_sums_opposite_and_cancel {j : ℕ} {B : SignedDigitExpansion} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) (hB : B.Is E) :
    Filtration2.IsOpposite (prefixPartitionSum W j E) (oppositeDigitSum W j B E) ∧ (InFixedPolar (prefixPartitionSum W j E) ∧ Invariant2 E (prefixPartitionSum W j E)) ∧
      (InFixedPolar (oppositeDigitSum W j B E) ∧ B.On2 (oppositeDigitSum W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (γ i)) → Filtration2.CancelsOnSteps (prefixPartitionSum W j E) (oppositeDigitSum W j B E) (weightedDigitConeSum D j γ E)) ∧
      ∀ y, B.IsAdapted W y → Filtration2.CancelsOnSteps (prefixPartitionSum W j E) (oppositeDigitSum W j B E) y := by
  have hOnRange := fun i (hi : i ∈ Finset.range j) => complementary_digit_opposites (W := W) hE hB (range_subset_of_mem_range hi)
    (partition_reduce_eq_low_digits (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.neg2 W) (partition_div_pow_eq_high_digits (Finset.mem_range.1 hi).le))
  obtain ⟨of_equiv2, outputNode, hProp, eval_pairing_cancels⟩ := box_sum_orthogonal_opposites (Finset.range j) (fun i hi => (hOnRange i hi).1)
    (fun i hi k hk => by
      obtain ⟨of_equiv2, -, -, digit, neg, -⟩ := hOnRange i hi
      have mem := fun s => partition_digits_mem_subcone hE (s := s) (orthogonal_set_subcone of_equiv2) fun a ha => digit a ha _ (partitionElement_fixedByStabilizer (hE.1.comp _))
      rw [partition_reduce_eq_low_digits (Finset.mem_range.1 hk).le, partition_div_pow_eq_high_digits (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (range_subset_of_mem_range hk), Orthogonal2.box of_equiv2 (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (hOnRange i hi).2.1) fun i hi => (hOnRange i hi).2.2.1
  have hFiltRel : Filtration2.IsOpposite (prefixPartitionSum W j E) (oppositeDigitSum W j B E) := of_equiv2
  refine ⟨of_equiv2, ⟨outputNode, prefix_partition_sum_fixed hE⟩, ⟨hProp, (on_closed_subcone B).1.coneSum fun i _ => (on_closed_subcone B).1.box _ ?_ _ B.on_top.2⟩,
    fun γ hγ => (hFiltRel.compatible_iff_inner_add_eq_zero _).2 (eval_pairing_cancels _ fun i hi => ?_),
    fun y hy => (hFiltRel.compatible_iff_inner_add_eq_zero _).2 (eval_pairing_cancels _ fun i hi => (hOnRange i hi).2.2.2.2.2 y hy)⟩
  · have fn := determined_comp (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((partitionElement_fixedByStabilizer (hE.1.of_determined fn)).mono fn).on hB.ge
  · exact (orthogonal_set_subcone (hOnRange i hi).1).coneSum fun a ha => (hOnRange i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (weighted_support_fixed_by_digit hE (Finset.mem_range.1 ha) (hγ a))
theorem prefix_partition_sum_equivariant (j : ℕ) : Eqv (prefixPartitionSum W j) := fun g E hE => by
  rw [prefixPartitionSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => smul_partitionElement g (hE.1.comp _)

private theorem first_digit_tail_independent {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    Uniform2 (slotCompression p 0 ∘ L) ∧ Uniform2 (down3 p j ∘ L) ∧ Indep (slotCompression p 0 ∘ L) (down3 p j ∘ L) :=
  nondegenerate_pair_iff.1 (nondegenerate_comp_bijective hL (digit_zero_down_bijective j))
private theorem digit_tail_eq_succ {j : ℕ} (i : ℕ) (L : SampleDomain → ZMod (p ^ (j + 1))) :
    slotCompression p i ∘ down3 p j ∘ L = slotCompression p (i + 1) ∘ L := funext fun _ => digit_down i j _
omit [W.IsDense] in
private theorem partition_prefix_succ {i j : ℕ} (hi : i ≤ j) {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    partitionValue W (reduce2 p (i + 1) ∘ L) = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (reduce2 p i ∘ down3 p j ∘ L) := by
  rw [← (partitionElement_pair_of_indep ((first_digit_tail_independent hL).2.2.mono (fun _ _ e => e) (determined_comp _ _))).1]
  refine partitionElement_eq_of_refines (fun _ _ e => (reduce_eq_iff_low_digits_eq (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, digit_down] using (reduce_eq_iff_low_digits_eq hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (reduce_eq_iff_low_digits_eq (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((reduce_eq_iff_low_digits_eq hi).2 fun a ha => by
      simpa only [Function.comp, digit_down] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem partition_first_digit_tail {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    partitionValue W L = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (down3 p j ∘ L) := by
  simpa only [Function.comp_def, reduce_self] using partition_prefix_succ (W := W) le_rfl hL

theorem prefix_partition_sum_succ {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    prefixPartitionSum W (j + 1) L = (j : ℝ≥0) • partitionValue W (slotCompression p 0 ∘ L) ⊞₂ prefixPartitionSum W j (down3 p j ∘ L) ∧
    prefixPartitionSum W (j + 1) L = prefixPartitionSum W j (reduce2 p j ∘ L) ⊞₂ partitionValue W (reduce2 p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := exists_flat_subcone_digits (W := W) hL
  have low : ∀ i < j + 1, partitionValue W (reduce2 p i ∘ L) ∈ 𝒦 := fun i hi =>
    partition_reduce_eq_low_digits (W := W) (E := L) hi.le ▸ partition_digits_mem_subcone hL (toClosedCone flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, partitionValue W (reduce2 p i ∘ down3 p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [partition_reduce_eq_low_digits (Finset.mem_range.1 hi).le]
    exact partition_digits_mem_subcone (first_digit_tail_independent hL).2.1 (toClosedCone flat)
      (fun a ha => digit_tail_eq_succ a L ▸ digit (a + 1) (by omega)) (range_subset_of_mem_range hi)
  constructor
  · rw [prefixPartitionSum, box_sum_range_succ_head flat low, partition_reduce_eq_low_digits (Nat.zero_le _), Finset.range_zero, partition_digits_empty, zero_box,
      finsetBoxSum_congr fun i hi => partition_prefix_succ (Finset.mem_range.1 hi).le hL,
      finsetBoxSum_box flat (fun _ _ => digit 0 (by omega)) high, cone_sum_const flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [prefixPartitionSum, box_sum_range_succ flat low]
    refine congrArg (· ⊞₂ _) (finsetBoxSum_congr fun i hi => congrArg _ (funext fun ω => ?_))
    exact (reduce_reduce (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem exists_flat_digit_support_cone (D : WeightedSupportSystem W) {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ γ, isAdmissibleWeight p γ → ∀ i < j, D.fibre_interp_indicator_eq_box_add γ (slotCompression p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, InFixedPolar x :=
  let ⟨𝒦, flat, mem, outputNode, _⟩ := D.flat (nondegenerate_digit_family hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (outputNode x hx).1⟩

theorem weighted_digit_sum_symmetric {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) : EquivariantPolarFamily (weightedDigitConeSum D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [weightedDigitConeSum, smul_finset_box_sum]
    exact finsetBoxSum_congr fun i hi => D.eqv _ (h i) g _ (nondegenerate_slot_pair hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, outputNode⟩ := exists_flat_digit_support_cone D hE
    exact outputNode _ ((toClosedCone flat).coneSum fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem weighted_digit_sum_linear_and_gram {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) (h' : ∀ i, isAdmissibleWeight p (γ' i)) (c : ℝ≥0)
    {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : weightedDigitConeSum D j (γ + γ') E = weightedDigitConeSum D j γ E ⊞₂ weightedDigitConeSum D j γ' E ∧
      weightedDigitConeSum D j (c • γ) E = c • weightedDigitConeSum D j γ E ∧
      pairing2 (weightedDigitConeSum D j γ E) (weightedDigitConeSum D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_digit_support_cone D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => nondegenerate_slot_pair hE (Finset.mem_range.1 hi)
  unfold weightedDigitConeSum
  refine ⟨?_, ?_, ?_⟩
  · rw [← finsetBoxSum_box flat m m']
    exact finsetBoxSum_congr fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [smul_finset_box_sum2]
    exact finsetBoxSum_congr fun i hi => D.smul (h i) (u i hi) c
  · rw [gram_finset_box_sum flat ((toClosedCone flat).coneSum m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_comm, gram_finset_box_sum flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, inner_comm, D.inner_eq_integral_mul (h i) (h' i) (u i hi)]
    intro k hk hki
    exact gram_eq_zero_of_indep (indep_digits_of_ne hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.symmetric2 (h' i)).outputNode _ (u i hi)) ((D.eqv _ (h' i)).perm_apply_eq_of_fixes_torsion (u i hi)) ((D.eqv _ (h k)).perm_apply_eq_of_fixes_torsion (u k hk))
theorem weighted_digit_sum_one {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : weightedDigitConeSum D j (fun _ => 1) E = partitionValue W E := by
  obtain ⟨𝒦, flat, digit⟩ := exists_flat_subcone_digits (W := W) hE
  rw [partition_eq_all_digits, partition_digits_eq_box_sum hE flat digit subset_rfl]
  exact finsetBoxSum_congr fun i hi => D.one _ (nondegenerate_slot_pair hE (Finset.mem_range.1 hi))
theorem weighted_digit_sum_up {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) {E : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 E) : (weightedDigitConeSum D j γ).up n E = weightedDigitConeSum D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_digit_support_cone D hE
  unfold LevelFunction.up weightedDigitConeSum
  beta_reduce
  rw [box_sum_range_of_tail_zero flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.topPath (nondegenerate_slot_pair hE hi')]]
  refine finsetBoxSum_congr fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => digit_reduce (Finset.mem_range.1 hi) h _)
private theorem weighted_digit_sum_succ {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) {L : SampleDomain → ZMod (p ^ (j + 1))}
    (hL : Uniform2 L) : weightedDigitConeSum D (j + 1) γ L =
      D.fibre_interp_indicator_eq_box_add (γ 0) (slotCompression p 0 ∘ L) ⊞₂ weightedDigitConeSum D j (fun i => γ (i + 1)) (down3 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_digit_support_cone D hL
  unfold weightedDigitConeSum
  simp only [digit_tail_eq_succ]
  exact box_sum_range_succ_head flat fun i hi => mem _ (hγ i) i hi
theorem approx_pull {j n : ℕ} (h : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {x x' : W.M.F}
    (hx : Invariant2 (reduce2 p j ∘ E) x) (hx' : Invariant2 (reduce2 p j ∘ E) x') (hn : ControlledApprox (prefixPartitionSum W j (reduce2 p j ∘ E)) x x') :
    ControlledApprox (prefixPartitionSum W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, reduce_self] using hn
  | succ n h ih =>
    have hCompNondeg : Uniform2 (reduce2 p n ∘ E) := hE.comp (balanced_reduce n.le_succ)
    have e : reduce2 p j ∘ E = reduce2 p j ∘ reduce2 p n ∘ E := funext fun ω => (reduce_reduce h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := exists_representing_block hCompNondeg
    have eval_pairing_cancels : ∀ {y : W.M.F}, Invariant2 (reduce2 p n ∘ E) y → Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y := fun hy =>
      SignedDigitExpansion.cancelsOnSteps_of_on (hy.on hB.ge)
    rw [(prefix_partition_sum_succ hE).2, ← hB.top]
    exact controlled_approx_box_direction (ih hCompNondeg hx hx' hn) B.of_equiv2 B.of_equiv2 (eval_pairing_cancels (hx.mono (determined_comp _ _))) (eval_pairing_cancels (prefix_partition_sum_fixed hCompNondeg))
      (eval_pairing_cancels (hx'.mono (determined_comp _ _))) (eval_pairing_cancels (prefix_partition_sum_fixed hCompNondeg))
theorem ControlledApprox.slotCompression {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, isAdmissibleWeight p (γ i)) {x : W.M.F} (h : ControlledApprox (prefixPartitionSum W j E) x (weightedDigitConeSum D j γ E)) :
    (∀ t : ℝ≥0, InFixedPolar (x ⊞₂ t • prefixPartitionSum W j E)) ∧ HasGaussianMoments x := by
  obtain ⟨B, hB⟩ := exists_representing_block hE
  obtain ⟨of_equiv2, n, n', eval_pairing_cancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  refine ⟨ControlledApprox.outputNode of_equiv2 (eval_pairing_cancels γ hγ) h ((weighted_digit_sum_symmetric hγ).outputNode E hE) fun q hq => ?_, ?_⟩
  · exact (cancellation_and_gram_of_invariant of_equiv2 ⟨n.1, n.2.finitely_supported hE.1⟩ ⟨n'.1, n'.2.finitely_supported⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_digit_support_cone D hE
    have sub := D.gaussian_moments_and_box hp (nondegenerate_digit_family hE) (fun i => γ i) fun i => hγ i
    rw [← box_sum_range_eq_fin flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [HasGaussianMoments, h.extendedGroupLaw.1, h.extendedGroupLaw.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem window_indicator_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  by_cases h : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, h]
private theorem admissible_one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
private theorem admissible_window_complement (η l : ℝ) : isAdmissibleWeight p (1 - windowIndicator η l) := admissible_one.sub2 (window_indicator_admissible (p := p) η l).1
private theorem window_add_complement (η l : ℝ) : windowIndicator η l + (1 - windowIndicator η l) = 1 :=
  funext fun μ => by rcases window_indicator_zero_or_one η l μ with h | h <;> simp [h]
theorem transition_weights_admissible {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : isAdmissibleWeight p γ) (i : ℕ) : isAdmissibleWeight p (transitionWeights η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, isAdmissibleWeight p γ → isAdmissibleWeight p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, isAdmissibleWeight.const 0]
  exact ((ite _ ((window_indicator_admissible η l).smul ϱ)).add (ite _ (hγ.mul (admissible_window_complement η l)))).add
    (ite _ (hγ.mul (window_indicator_admissible η l)))
private theorem integrable_admissible_weight (D : WeightedSupportSystem W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.measure_finite_support_mass
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrable_mul2 (D : WeightedSupportSystem W) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_admissible_weight D (hγ.mul hγ')
private theorem sum_transition_weights_mul (j : ℕ) (ϱ secondWeight : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (transitionWeights η l j ϱ γ i μ * transitionWeights η l j secondWeight γ' i μ : ℝ) =
      ϱ * secondWeight * (j * windowIndicator η l μ) + γ μ * γ' μ := by
  rcases window_indicator_zero_or_one η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [transitionWeights, ite_apply, h, hi]]
    simp [transitionWeights, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * secondWeight : ℝ)) fun i hi => by
      simp [transitionWeights, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [transitionWeights, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem Orthogonal2.three_le_prime (h : Orthogonal2 p η l) : 3 ≤ p := le_trans (by norm_num) h.hScaledBound8
theorem gram_transition_digit_sums (h : Orthogonal2 p η l) {j : ℕ} {ϱ secondWeight : ℝ≥0} {γ γ'} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : pairing2 (degree4 D η l j ϱ γ L) (degree4 D η l j secondWeight γ' L) =
      ϱ * secondWeight * (j * dyadicScale η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  rw [degree4, degree4, (weighted_digit_sum_linear_and_gram (transition_weights_admissible hγ) (transition_weights_admissible hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    integrable_mul2 D (transition_weights_admissible hγ i) (transition_weights_admissible hγ' i)]
  simp only [sum_transition_weights_mul]
  rw [integral_add (((integrable_admissible_weight D (window_indicator_admissible η l)).const_mul _).const_mul _) (integrable_mul2 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.measure_eq_canonical h.three_le_prime, h.window_indicator_moments.1]

section Residue
variable {j : ℕ} {E : SampleDomain → ZMod (p ^ j)}
private theorem window_digit_sum_symmetric : EquivariantPolarFamily (windowDigitSum D η l j) := weighted_digit_sum_symmetric fun _ => window_indicator_admissible η l
private theorem complement_digit_sum_symmetric : EquivariantPolarFamily (complementDigitSum D η l j) := weighted_digit_sum_symmetric fun _ => admissible_window_complement η l
private theorem window_box_complement_eq_partition (hE : Uniform2 E) : windowDigitSum D η l j E ⊞₂ complementDigitSum D η l j E = partitionValue W E := by
  rw [← weighted_digit_sum_one (D := D) hE, ← window_add_complement η l]
  exact (weighted_digit_sum_linear_and_gram (fun _ => window_indicator_admissible η l) (fun _ => admissible_window_complement η l) 0 hE).1.symm
private theorem gram_window_complement_zero (hE : Uniform2 E) : pairing2 (windowDigitSum D η l j E) (complementDigitSum D η l j E) = 0 := by
  rw [windowDigitSum, complementDigitSum, (weighted_digit_sum_linear_and_gram (fun _ => window_indicator_admissible η l) (fun _ => admissible_window_complement η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases window_indicator_zero_or_one η l μ with h | h <;> simp [h]
private theorem window_digit_sum_norm_sq (h : Orthogonal2 p η l) (hE : Uniform2 E) : norm2 (windowDigitSum D η l j E) ^ 2 = j * dyadicScale η := by
  have sq : ∀ μ, (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := fun μ => by
    rcases window_indicator_zero_or_one η l μ with h | h <;> simp [h]
  rw [← inner_self, windowDigitSum, (weighted_digit_sum_linear_and_gram (fun _ => window_indicator_admissible η l) (fun _ => window_indicator_admissible η l) 0 hE).2.2]
  simp [sq, D.measure_eq_canonical h.three_le_prime, h.window_indicator_moments.1]
private theorem gram_partition_complement (hE : Uniform2 E) : pairing2 (partitionValue W E) (complementDigitSum D η l j E) = norm2 (complementDigitSum D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => admissible_window_complement (p := p) η l
  rw [← inner_self, ← weighted_digit_sum_one (D := D) hE, complementDigitSum, (weighted_digit_sum_linear_and_gram (fun _ => admissible_one) compl 0 hE).2.2,
    (weighted_digit_sum_linear_and_gram compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases window_indicator_zero_or_one η l μ with h | h <;> simp [h]
end Residue

section F
variable {j : ℕ} {A A' : LevelFunction W j}
private theorem symmetric_prepend_digit (hA : EquivariantPolarFamily A) : EquivariantPolarFamily (prependDigit A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := first_digit_tail_independent hL
  · rw [prependDigit, smul_box2, smul_partitionElement g e.1, hA.eqv g _ L₁]
    rfl
  · exact (invariantPart_and_polar_box_of_indep ind (polar_partitionElement e.1) (partitionElement_fixedByStabilizer e.1) (hA.eqv.perm_apply_eq_of_fixes_torsion L₁)).2 (hA.outputNode _ L₁)
omit [W.IsDense] in
private theorem prepend_digit_up {n : ℕ} (h : j ≤ n) (A : LevelFunction W j) : (prependDigit A).up (n + 1) = prependDigit (A.up n) := funext fun L => by
  have e₁ : slotCompression p 0 ∘ reduce2 p (j + 1) ∘ L = slotCompression p 0 ∘ L := funext fun ω => digit_reduce (by omega) (by omega) _
  have e₂ : down3 p j ∘ reduce2 p (j + 1) ∘ L = reduce2 p j ∘ down3 p n ∘ L := funext fun ω => (reduce_down h _).symm
  simp only [LevelFunction.up, prependDigit, e₁, e₂]
private theorem paired_digit_tail_decomposition {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) {x y : W.M.F}
    (hx : Invariant2 (down3 p j ∘ L) x) (hy : Invariant2 (down3 p j ∘ L') y) :
    (partitionValue W (slotCompression p 0 ∘ L) ⊞₂ x) ⊞₂ (partitionValue W (slotCompression p 0 ∘ L') ⊞₂ y) = partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    Uniform2 (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) ∧
    Indep (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) := by
  have all : Uniform2 (pair2 (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) (pair2 (down3 p j ∘ L) (down3 p j ∘ L'))) :=
    (nondegenerate_comp_bijective hL ((digit_zero_down_bijective j).prodMap (digit_zero_down_bijective j))).comp
      (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := nondegenerate_pair_iff.1 all
  obtain ⟨e, e', hIndep13⟩ := nondegenerate_pair_iff.1 low
  have hx := hx.mono (fst_factors_through_pair _ (down3 p j ∘ L'))
  have hy := hy.mono (snd_factors_through_pair (down3 p j ∘ L) _)
  refine ⟨?_, (dist_box_and_assoc_of_indep ind (polar_partitionElement low.1) (partitionElement_fixedByStabilizer low.1) hx hy).2, high, ind⟩
  rw [(partitionElement_pair_of_indep hIndep13).1]
  exact (indep_product_formulas ind (polar_partitionElement e.1) (polar_partitionElement e'.1) ((partitionElement_pair_of_indep (W := W) hIndep13).1 ▸ polar_partitionElement low.1)
    ((partitionElement_fixedByStabilizer e.1).mono (fst_factors_through_pair _ _)) ((partitionElement_fixedByStabilizer e'.1).mono (snd_factors_through_pair _ _)) hx hy).2.2
private theorem prepend_digit_mono (hA : Eqv A) (hF : Le A (partitionValue W)) (hA' : Eqv A') (h : Le A A') : Le (prependDigit A) (prependDigit A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := exists_down_add_carry (p := p) j
  have hS := nondegenerate_pair_add_left hL
  have high := fun {M : SampleDomain → ZMod (p ^ (j + 1))} (hM : Uniform2 (pair2 M L')) =>
    nondegenerate_pair_iff.1 (nondegenerate_pair_comp_balanced hM (balanced_down j) (balanced_down j))
  have fix' := hA'.perm_apply_eq_of_fixes_torsion (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := paired_digit_tail_decomposition hS (hA.perm_apply_eq_of_fixes_torsion (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := paired_digit_tail_decomposition hL (hA.perm_apply_eq_of_fixes_torsion (high hL).1) fix'
  have sum := (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left u)).1
  have fn : determinedBy (fun ω => (down3 p j ∘ L) ω + (down3 p j ∘ L') ω) (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) :=
    determined_comp (fun c : _ × _ => c.1 + c.2) _
  have low : partitionValue W (pair2 (slotCompression p 0 ∘ fun ω => L ω + L' ω) (slotCompression p 0 ∘ L')) = partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) := by
    refine partitionElement_eq_of_refines (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, digit_zero_add] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := box_partition_indep_shift hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [prependDigit, prependDigit, prependDigit, s₁, s₂, t₁, low, ← h _ _ u, (dist_box_and_assoc_of_indep ind (polar_partitionElement loc) (partitionElement_fixedByStabilizer loc)
    ((hA.perm_apply_eq_of_fixes_torsion sum).mono fn) (fix'.mono (snd_factors_through_pair _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem zero_is_growth_function (h : Orthogonal2 p η l) : Good D η l 0 fun _ => 0 where
  symmetric2 := ⟨fun g _ _ => action_zero g, fun _ _ => zero_inFixedPolar⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  controlled_approx_of_same_point _ _ := controlled_approx_of_translate_eq (t := 0) (congrArg (· ⊞₂ _) (finsetBoxSum_empty _).symm)
  mass _ _ := by simp
  up_le _ _ _ := rfl
namespace Good
variable (h : Orthogonal2 p η l) {j : ℕ} {G : LevelFunction W j} (hG : Good D η l j G)
include h hG
theorem norm_sq_eq_weighted_step_sum {E} (hE : Uniform2 E) : norm2 (G E) ^ 2 = j * dyadicScale η := by rw [(hG.controlled_approx_of_same_point E hE).extendedGroupLaw.2.1, window_digit_sum_norm_sq h hE]
theorem box_complement_and_gram_zero {E} (hE : Uniform2 E) : G E ⊞₂ complementDigitSum D η l j E = partitionValue W E ∧ pairing2 (G E) (complementDigitSum D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exists_representing_block hE
  obtain ⟨of_equiv2, -, -, eval_pairing_cancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  have le := gram_le_add_asymptotic_dist_mul_norm (x := G E) of_equiv2 (eval_pairing_cancels _ fun _ => window_indicator_admissible η l) (eval_pairing_cancels _ fun _ => admissible_window_complement η l)
  change pairing2 (G E) (complementDigitSum D η l j E) ≤ pairing2 (windowDigitSum D η l j E) (complementDigitSum D η l j E) + asymptoticDist _ _ (windowDigitSum D η l j E) * _ at le
  rw [hG.controlled_approx_of_same_point E hE, zero_mul, add_zero, gram_window_complement_zero hE] at le
  have top := normOf_box_sq (windowDigitSum D η l j E) (complementDigitSum D η l j E)
  rw [window_box_complement_eq_partition hE, gram_window_complement_zero hE, window_digit_sum_norm_sq h hE] at top
  have sq := dist_sq_eq_norm_sq_sub_inner (partitionValue W E) (G E ⊞₂ complementDigitSum D η l j E)
  rw [gram_box_add hE (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hE) (complement_digit_sum_symmetric.eqv.perm_apply_eq_of_fixes_torsion hE), normOf_box_sq, hG.norm_sq_eq_weighted_step_sum h hE, hG.mass E hE, gram_partition_complement hE,
    top] at sq
  have nonneg := sq_nonneg (dist (partitionValue W E) (G E ⊞₂ complementDigitSum D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem le_partition : Le G (partitionValue W) :=
  le_congr_nondegenerate (le_box_right hG.symmetric2 hG.symmetric2.eqv complement_digit_sum_symmetric.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.box_complement_and_gram_zero h hE).1
theorem up_properties {n : ℕ} (hn : j ≤ n) : EquivariantPolarFamily (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (partitionValue W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, Uniform2 E → pairing2 (partitionValue W E) (G.up n E) = j * dyadicScale η) ∧
    ∀ E, Uniform2 E → ControlledApprox (prefixPartitionSum W n E) (G.up n E) (weightedDigitConeSum D n (fun i => if i < j then windowIndicator η l else 0) E) := by
  have low := fun {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) => hE.comp (balanced_reduce hn)
  refine ⟨symmetric_comp_balanced hG.symmetric2 (balanced_reduce hn), le_comp_balanced_additive hG.flat (balanced_reduce hn) (reduce_add hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := nondegenerate_pair_iff.1 hE
    have := box_partition_indep_shift hG.symmetric2.eqv (hG.le_partition h) (low u) (ind.mono (determined_comp _ _) fun _ _ e => e) (reduce2 p j)
    rw [box_comm, box_comm (G.up n E)]
    simpa only [LevelFunction.up, Function.comp_def, reduce_add hn] using this
  · obtain ⟨β', hβ⟩ := isUnit_reduce hn β.isUnit
    simpa only [LevelFunction.up, Function.comp_def, reduce_mul hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := exists_representing_block hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exists_block_split_digits hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 (nondegenerate_complementary_digits hE (Finset.range_subset_range.2 hn))
    have fix : Invariant2 (digitsEquiv p (Finset.range j) E) (G.up n E) := (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (low hE)).mono
      (determinedBy_digits_of_eq fun _ _ e => (reduce_eq_iff_low_digits_eq hn).2 (by simpa using e))
    rw [← hB.top, split.top_and_neg_decomposition.1, h₁.top, h₂.top, box_comm, gram_box_of_indep ind.symm (polar_partitionElement u'.1) (partitionElement_fixedByStabilizer u'.1)
      (partitionElement_fixedByStabilizer u.1) fix, ← partition_reduce_eq_low_digits hn, hG.mass _ (low hE)]
  · rw [← weighted_digit_sum_up hn (fun _ => window_indicator_admissible η l) hE]
    exact approx_pull hn hE (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (low hE)) (window_digit_sum_symmetric.eqv.perm_apply_eq_of_fixes_torsion (low hE)) (hG.controlled_approx_of_same_point _ (low hE))
theorem prepend_digit_symmetric : EquivariantPolarFamily (prependDigit G) := symmetric_prepend_digit hG.symmetric2
theorem prepend_box_tail_complement {L} (hL : Uniform2 L) : prependDigit G L ⊞₂ tailComplementSum D η l j L = partitionValue W L := by
  obtain ⟨e, L₁, ind⟩ := first_digit_tail_independent hL
  rw [prependDigit, tailComplementSum, ← (dist_box_and_assoc_of_indep ind (polar_partitionElement e.1) (partitionElement_fixedByStabilizer e.1) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion L₁) (complement_digit_sum_symmetric.eqv.perm_apply_eq_of_fixes_torsion L₁)).2,
    (hG.box_complement_and_gram_zero h L₁).1, partition_first_digit_tail hL]
theorem prepend_digit_mass_and_norm_sq {L} (hL : Uniform2 L) : pairing2 (partitionValue W L) (prependDigit G L) = Real.log p + j * dyadicScale η ∧
    norm2 (prependDigit G L) ^ 2 = Real.log p + j * dyadicScale η := by
  obtain ⟨e, L₁, ind⟩ := first_digit_tail_independent hL
  have prod := fun {y : W.M.F} (hy : Invariant2 (down3 p j ∘ L) y) =>
    (gram_and_box_add_smul_of_indep ind (polar_partitionElement e.1) (partitionElement_fixedByStabilizer e.1) hy (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, normFromZero_partitionElement_sq e.1, e.H, ZMod.card] at prod
  rw [partition_first_digit_tail hL, ← inner_self, prependDigit, prod (partitionElement_fixedByStabilizer L₁.1), prod (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion L₁), hG.mass _ L₁, inner_self,
    hG.norm_sq_eq_weighted_step_sum h L₁]
  exact ⟨rfl, rfl⟩
theorem prepend_digit_unit_invariant (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Uniform2 L) : prependDigit G (fun ω => β * L ω) = prependDigit G L := by
  obtain ⟨e, L₁, ind⟩ := first_digit_tail_independent hL
  obtain ⟨κ, hκ⟩ := exists_down_mul_carry j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := isUnit_reduce j.le_succ β.isUnit
  obtain ⟨u, hIndep13⟩ := ind.symm.shearMatrix L₁ fun _ => β'.mulLeft
  have low : partitionValue W (slotCompression p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = partitionValue W (slotCompression p 0 ∘ L) := by
    refine partitionElement_eq_of_refines (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, digit_zero_mul] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((isUnit_iff_digit_zero_ne_zero _).1 β.isUnit) e]
  have carry := box_partition_indep_shift hG.symmetric2.eqv (hG.le_partition h) u hIndep13 κ
  rw [prependDigit, prependDigit, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem prepend_digit_flat : Le (prependDigit G) (prependDigit G) := prepend_digit_mono hG.symmetric2.eqv (hG.le_partition h) hG.symmetric2.eqv hG.flat
theorem prepend_digit_le_partition : Le (prependDigit G) (partitionValue W) :=
  le_congr_nondegenerate (prepend_digit_mono hG.symmetric2.eqv (hG.le_partition h) partitionElement_equivariant (hG.le_partition h)) (fun _ _ => rfl) fun _ hL => (partition_first_digit_tail hL).symm
theorem prepend_box_up_shear_invariant {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) :
    prependDigit G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = prependDigit G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, hIndep⟩ := nondegenerate_pair_iff.1 hL
  obtain ⟨e, L₁, ind⟩ := first_digit_tail_independent u
  have high := nondegenerate_pair_comp_balanced hL (balanced_down j) (balanced_reduce j.le_succ)
  obtain ⟨-, low, hIndep13⟩ := nondegenerate_pair_iff.1 high
  have hIndepPair6 : Indep (slotCompression p 0 ∘ L) (pair2 (down3 p j ∘ L) (reduce2 p j ∘ L')) :=
    ((hIndep.symm.mono (determined_comp (reduce2 p j) L') (determined_comp (fun x => (slotCompression p 0 x, down3 p j x)) L)).box_assoc2 ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (dist_box_and_assoc_of_indep (y := y) hIndepPair6 (polar_partitionElement e.1) (partitionElement_fixedByStabilizer e.1) hy
    ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion low).mono (snd_factors_through_pair _ _))).2
  have shift : prependDigit G (fun ω => L ω + p * L' ω) =
      partitionValue W (slotCompression p 0 ∘ L) ⊞₂ G fun ω => (down3 p j ∘ L) ω + (reduce2 p j ∘ L') ω := by
    simp only [prependDigit, Function.comp_def, ← up_reduce_eq_mul, down_and_digit_zero_add_up]
  rw [shift, prependDigit, LevelFunction.up, ← cancel ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion L₁).mono (fst_factors_through_pair _ _)), ← hG.flat _ _ high,
    cancel ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left high)).1).mono (determined_comp (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem symmetric_tail_complement_sum : EquivariantPolarFamily (tailComplementSum D η l j) := symmetric_comp_balanced complement_digit_sum_symmetric (balanced_down j)
theorem prepend_up_gram_and_nonpositive {L} (hL : Uniform2 L) : pairing2 (prependDigit G L) (G.up (j + 1) L) = j * dyadicScale η ∧
    pairing2 (tailComplementSum D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, InFixedPolar (a • prependDigit G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨symmetric2, flat, le, -, mass, -⟩ := hG.up_properties h j.le_succ
  have fix := (hG.prepend_digit_symmetric h).eqv.perm_apply_eq_of_fixes_torsion hL
  have hEqvL := (symmetric_tail_complement_sum (D := D) (η := η) (l := l)).eqv.perm_apply_eq_of_fixes_torsion hL
  have h₂ := gram_lower_of_approx_shift symmetric2 (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (approx_shift_invariant_of_le hG.up_le hL)
  rw [Function.id_comp, zero_mul, sub_zero, LevelFunction.up, hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce j.le_succ))] at h₂
  have h₀ := gram_nonneg_of_le_self symmetric2 flat hL (hEqvL.fixed_by_finite_coord_stabilizer hL.1)
  have h₁ := inner_box_left_of_compatible (G.up (j + 1) L) (prependDigit G L) (tailComplementSum D η l j L)
  rw [hG.prepend_box_tail_complement h hL, inner_comm _ (partitionValue W L), mass L hL] at h₁
  have e₁ : pairing2 (G.up (j + 1) L) (prependDigit G L) = j * dyadicScale η := by linarith
  have e₂ : pairing2 (G.up (j + 1) L) (tailComplementSum D η l j L) = 0 := by linarith
  refine ⟨(inner_comm _ _).trans e₁, (inner_comm _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := exists_representing_block hL
  obtain ⟨of_equiv2, outputNode, on, eval_pairing_cancels⟩ := composeLeft ⟨(hG.prepend_digit_symmetric h).outputNode L hL, fix.on hB.ge⟩ ⟨symmetric_tail_complement_sum.outputNode L hL, hEqvL.on hB.ge⟩
    ((hG.prepend_box_tail_complement h hL).trans hB.top.symm)
  have hTopProp := (eval_pairing_cancels _ ((symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL).on hB.ge)).2 (by rw [hB.top, inner_comm, mass L hL, e₁, e₂, add_zero])
  rw [box_comm]
  exact (polar_box_smul_opposites of_equiv2 ⟨(hG.prepend_digit_symmetric h).outputNode L hL, fix.finitely_supported hL.1⟩ ⟨outputNode, on.finitely_supported⟩ ((symmetric2.outputNode L hL).smul b)
    ((of_equiv2.compatible_iff_inner_add_eq_zero _).2 (Orthogonal2.smul ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 hTopProp) b)) a).1
theorem tail_complement_symmetric : EquivariantPolarFamily (tailComplementSum D η l j) := symmetric_tail_complement_sum
theorem prepend_and_up_controlled_approx {L} (hL : Uniform2 L) : ControlledApprox (prefixPartitionSum W (j + 1) L) (prependDigit G L) (degree4 D η l j 1 1 L) ∧
    ControlledApprox (prefixPartitionSum W (j + 1) L) (G.up (j + 1) L) (degree4 D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := first_digit_tail_independent hL
  constructor
  · have first : transitionWeights η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (window_add_complement η l)
      rcases j with _ | j <;> simp [transitionWeights, add_comm]
    have hDownEq : weightedDigitConeSum D j (fun i => transitionWeights η l j 1 1 (i + 1)) (down3 p j ∘ L) = windowDigitSum D η l j (down3 p j ∘ L) := by
      refine finsetBoxSum_congr fun i hi => congrArg (D.fibre_interp_indicator_eq_box_add · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [transitionWeights, hj, hj.ne]
      · simp [transitionWeights, ← hj]
    rw [degree4, weighted_digit_sum_succ (transition_weights_admissible admissible_one) hL, first, hDownEq, D.one _ e, (prefix_partition_sum_succ hL).1]
    exact controlled_approx_box_add_of_indep ind (polar_partitionElement e.1) (partitionElement_fixedByStabilizer e.1) (prefix_partition_sum_fixed L₁) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion L₁) (window_digit_sum_symmetric.eqv.perm_apply_eq_of_fixes_torsion L₁) j
      (hG.controlled_approx_of_same_point _ L₁)
  · have hWeightsZero : transitionWeights η l j 1 0 = fun i => if i < j then windowIndicator η l else 0 := funext fun i => by simp [transitionWeights]
    rw [degree4, hWeightsZero]
    exact (hG.up_properties h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem up_le_prepend_of_bounds {G' : LevelFunction W (j + 1)} (hG' : EquivariantPolarFamily G') (hF : Le G' (partitionValue W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (prependDigit G)) : Le (G'.up (j + 2)) (prependDigit G') := by
  obtain ⟨symmetric2, -, le, -⟩ := hG.up_properties h j.le_succ
  have up : Le (G'.up (j + 2)) ((prependDigit G).up (j + 2)) :=
    le_comp_balanced_additive h₂ (balanced_reduce (j + 1).le_succ) (reduce_add (j + 1).le_succ)
  rw [prepend_digit_up j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (balanced_reduce (j + 1).le_succ)) (symmetric_prepend_digit symmetric2) (symmetric_prepend_digit hG').eqv up
    (prepend_digit_mono symmetric2.eqv le hG'.eqv h₁)
end Good

end AuxiliaryTheory.PrimeCoordinates
