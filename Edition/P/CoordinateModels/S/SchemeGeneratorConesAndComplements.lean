/- Reading edition
Compares scheme generators with weighted digit sums to establish flatness, weight
linearity, complementary decompositions and orthogonality between cones from jointly
nondegenerate coordinates.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.CoordinateModels.W.WindowWeightSchemeExistence
public import P.PrimeCoordinates.D.DigitCombinationsOfCoordinates
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.PrimeCoordinates.U.UniformPairsAndEquivariantBoxSums

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def combined_hypotheses (D : WeightedSupportSystem W) (n : ℕ) : LevelFunction W n := weighted_digit_sum_mem D n fun _ => 1 - windowOne p

open AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry in
private theorem gram_partition_eq_of_fixed_reduction [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {x : W.M.F}
    (hx : Invariant2 (reduce2 p j ∘ E) x) : pairing2 (partitionValue W E) x = pairing2 (partitionValue W (reduce2 p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.exists_representing_block
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exists_block_split_digits hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 (nondegenerate_complementary_digits hE (Finset.range_subset_range.2 hj))
  have fix : Invariant2 (digitsEquiv p (Finset.range j) E) x :=
    hx.mono (determinedBy_digits_of_eq fun _ _ e => (reduce_eq_iff_low_digits_eq hj).2 (by simpa using e))
  rw [← hB.top, split.top_and_neg_decomposition.1, h₁.top, h₂.top, box_comm,
    gram_box_of_indep ind.symm (polar_partitionElement u'.1) (partitionElement_fixedByStabilizer u'.1) (partitionElement_fixedByStabilizer u.1) fix, ← partition_reduce_eq_low_digits hj]

namespace Scheme2
variable (S : Scheme2 D)

def coneGenerators (n : ℕ) (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, isWindowWeight p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = combined_hypotheses D n E ∨ x = partitionValue W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : LevelFunction W n := fun E =>
  S.Z (lam • windowOne p - γ) n E ⊞₂ lam • combined_hypotheses D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : SampleDomain → ZMod (p ^ n)} {lam : ℝ≥0}

theorem generator_full_eq_scheme (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => reduce_self _)
theorem generator_up (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := RowInterpolation.up_up h h' _
theorem generator_zero_level (hγ : isWindowWeight p γ) (hE : Uniform2 E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (RowInterpolation.nondegenerate_reduce n.zero_le hE)
theorem up_symmetric (hγ : isWindowWeight p γ) (hj : j ≤ n) : EquivariantPolarFamily (S.G γ n j) := RowInterpolation.symmetric_up2 hj (S.symmetric2 γ j hγ)
theorem generator_fixed_by_reduced_stabilizer (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) : Invariant2 (reduce2 p j ∘ E) (S.G γ n j E) :=
  (S.symmetric2 γ j hγ).eqv.perm_apply_eq_of_fixes_torsion (RowInterpolation.nondegenerate_reduce hj hE)
theorem generator_unit_invariant (hγ : isWindowWeight p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := RowInterpolation.up_unit_invariant hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem generator_controlled_by_digit_sum (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    ControlledApprox (prefixPartitionSum W n E) (S.G γ n j E) (weighted_digit_sum_mem D n (fun i => if i < j then γ else 0) E) := by
  have low := RowInterpolation.nondegenerate_reduce hj hE
  rw [← weighted_digit_sum_up hj (fun _ => hγ.1) hE]
  exact approx_pull hj hE (S.generator_fixed_by_reduced_stabilizer hγ hj hE) ((weighted_digit_sum_symmetric fun _ => hγ.1).eqv.perm_apply_eq_of_fixes_torsion low) (S.controlled_approx_of_same_point γ j _ hγ low)
theorem gram_partition_generator (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) : pairing2 (partitionValue W E) (S.G γ n j E) = j * logIntegral p γ :=
  (gram_partition_eq_of_fixed_reduction hj hE (S.generator_fixed_by_reduced_stabilizer hγ hj hE)).trans (S.mass γ j _ hγ (RowInterpolation.nondegenerate_reduce hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem isAdmissibleWeight_low (hγ : isWindowWeight p γ) (j i : ℕ) : isAdmissibleWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, DigitCombination.zero_weight_admissible]
omit [W.IsDense] in
private theorem complement_weight_admissible : isAdmissibleWeight p (1 - windowOne p) := DigitCombination.is_admissible_weight_one.sub2 (isWindowWeight_windowOne (p := p)).1.1
omit [W.IsDense] in
private theorem weight_mul_complement_eq_zero (hγ : isWindowWeight p γ) (μ : ℝ) : (γ μ * (1 - windowOne p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ admissibleWindow p
  · simp [windowOne, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem indicator_add_complement : windowOne p + (1 - windowOne p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ admissibleWindow p <;> simp [windowOne, hμ]
omit [W.IsDense] in
private theorem weight_le_smul_indicator (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • windowOne p := fun μ => by
  by_cases hμ : μ ∈ admissibleWindow p
  · simpa [windowOne, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem supported_smul_indicator_sub (hγ : isWindowWeight p γ) (lam : ℝ≥0) : isWindowWeight p (lam • windowOne p - γ) := (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1

theorem complement_digit_sum_symmetric2 (n : ℕ) : EquivariantPolarFamily (combined_hypotheses D n) := weighted_digit_sum_symmetric fun _ => complement_weight_admissible

include S in
private theorem gram_weightedDigitSum_low_eq_sum (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, isAdmissibleWeight p (δ i)) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (weighted_digit_sum_mem D n δ E) = ∑ i ∈ Finset.range j, logInner p γ (δ i) := by
  rw [(weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) hδ 1 hE).2.2, D.measure_eq_canonical (by have := S.hScaledBound8; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), logInner]
include S in
private theorem gram_weightedDigitSum_low_eq (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (weighted_digit_sum_mem D n (low γ' j') E) = (min j j' : ℕ) * logInner p γ γ' := by
  rw [S.gram_weightedDigitSum_low_eq_sum hγ hj hE (isAdmissibleWeight_low hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, logInner],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem gram_weightedDigitSum_combined_eq_zero (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (combined_hypotheses D n E) = 0 := by
  rw [combined_hypotheses, S.gram_weightedDigitSum_low_eq_sum hγ hj hE fun _ => complement_weight_admissible]
  simp only [logInner, weight_mul_complement_eq_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem gram_weightedDigitSum_partition (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (partitionValue W E) = j * logIntegral p γ := by
  rw [← weighted_digit_sum_one (D := D) hE, S.gram_weightedDigitSum_low_eq_sum hγ hj hE fun _ => DigitCombination.is_admissible_weight_one]
  simp [logInner, logIntegral]

private inductive LowRelation (S : Scheme2 D) (n : ℕ) (E : SampleDomain → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jets {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : isWindowWeight p γ) (hj : j ≤ n) : LowRelation S n E (S.G γ n j E) (weighted_digit_sum_mem D n (low γ j) E)
  | combined_hypotheses : LowRelation S n E (combined_hypotheses D n E) (combined_hypotheses D n E)
  | top : LowRelation S n E (partitionValue W E) (partitionValue W E)

omit [W.IsDense] in
private theorem cone_iff_exists_related_span {x : W.M.F} : Cone (S.coneGenerators n E) x ↔ ∃ y, Span (LowRelation S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.jets hγ hj)⟩, ⟨_, .gen .combined_hypotheses⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | jets hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | combined_hypotheses => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem generator_mono_level (hγ : isWindowWeight p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  DigitCombination.taggedSlot_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem LowRelation.perm_apply_eq_of_fixes_torsion {S : Scheme2 D} (hE : Uniform2 E) {x y : W.M.F} (h : LowRelation S n E x y) : Invariant2 E x := by
  cases h with
  | jets hγ hj => exact (S.up_symmetric hγ hj).eqv.perm_apply_eq_of_fixes_torsion hE
  | combined_hypotheses => exact (complement_digit_sum_symmetric2 n).eqv.perm_apply_eq_of_fixes_torsion hE
  | top => exact partitionElement_fixedByStabilizer hE.1

private theorem gram_le_of_lowRelation (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) {x y : W.M.F} (hx : LowRelation S n E x y) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) y ≤ pairing2 (S.G γ n j E) x := by
  have fix := hx.perm_apply_eq_of_fixes_torsion hE
  cases hx with
  | jets hγ' hj' => exact ((S.gram_weightedDigitSum_low_eq hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | combined_hypotheses =>
    exact (S.gram_weightedDigitSum_combined_eq_zero hγ hj hE).trans_le (gram_nonneg_of_le_self (S.up_symmetric hγ hj) (S.generator_mono_level hγ le_rfl hj) hE (fix.fixed_by_finite_coord_stabilizer hE.1))
  | top => rw [S.gram_weightedDigitSum_partition hγ hj hE, inner_comm, S.gram_partition_generator hγ hj hE]

private theorem gram_le_of_relations (hE : Uniform2 E) {x y x' y' : W.M.F} (hx : LowRelation S n E x y) (hx' : LowRelation S n E x' y') :
    pairing2 y y' ≤ pairing2 x x' := by
  cases hx with
  | jets hγ hj => exact S.gram_le_of_lowRelation hγ hj hE hx'
  | combined_hypotheses =>
    cases hx' with
    | jets hγ hj => rw [inner_comm, inner_comm (combined_hypotheses D n E)]; exact S.gram_le_of_lowRelation hγ hj hE .combined_hypotheses
    | combined_hypotheses => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | jets hγ hj => rw [inner_comm, inner_comm (partitionValue W E)]; exact S.gram_le_of_lowRelation hγ hj hE .top
    | combined_hypotheses => exact le_rfl
    | top => exact le_rfl

private theorem exists_stepLevel_relation (hE : Uniform2 E) : ∃ targetFiltration, ControlledSpanData (prefixPartitionSum W n E) targetFiltration (DigitCombination.digitSumSet D E) (LowRelation S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_representing_block
  obtain ⟨hDigitSumsOpposite, -, -, hEvalPairingCancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  refine ⟨oppositeDigitSum W n B E, hDigitSumsOpposite, DigitCombination.digitSumSet_flat hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.gram_le_of_relations hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hEvalPairingCancels γ hγ
  · cases hx with
    | jets hγ hj => exact ⟨_, isAdmissibleWeight_low hγ _, rfl⟩
    | combined_hypotheses => exact ⟨_, fun _ => complement_weight_admissible, rfl⟩
    | top => exact ⟨_, fun _ => DigitCombination.is_admissible_weight_one, (weighted_digit_sum_one hE).symm⟩
  · cases hx with
    | jets hγ hj => exact S.generator_controlled_by_digit_sum hγ hj hE
    | combined_hypotheses => exact ControlledApprox.refl2 _ _
    | top => exact ControlledApprox.refl2 _ _

theorem generator_cone_flat_polar_fixed (hE : Uniform2 E) : FlatSubcone {x | Cone (S.coneGenerators n E) x} ∧
    ∀ x, Cone (S.coneGenerators n E) x → InFixedPolar x ∧ Invariant2 E x := by
  obtain ⟨_, G⟩ := S.exists_stepLevel_relation hE
  simp only [S.cone_iff_exists_related_span]
  refine ⟨G.flatSubcone_domain, fun x ⟨y, hx⟩ => ⟨?_, hx.left_mem (stabilizer_fixed_closed_subcone E).1 fun _ _ h => h.perm_apply_eq_of_fixes_torsion hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.combine_mem hx
  simpa using ((G.controlledApprox hx).slotCompression hE (by have := S.hScaledBound8; omega) hγ).1 0

theorem generator_add_weight (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hj : j ≤ n) (hE : Uniform2 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.exists_stepLevel_relation hE
  refine G.left_unique (.gen (.jets (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) (isAdmissibleWeight_low hγ' j) 1 hE).1]
  exact .box (.gen (.jets hγ hj)) (.gen (.jets hγ' hj))
theorem generator_smul_weight (hγ : isWindowWeight p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : Uniform2 E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.exists_stepLevel_relation hE
  refine G.left_unique (.gen (.jets (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    DigitCombination.weighted_digit_sum_smul hE (isAdmissibleWeight_low hγ j)]
  exact .smul c (.gen (.jets hγ hj))
omit [W.IsDense] in
private theorem generator_mem_cone (hγ : isWindowWeight p γ) (hj : j ≤ n) : Cone (S.coneGenerators n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem generator_finset_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, isWindowWeight p (f i)) (hj : j ≤ n) (hE : Uniform2 E) :
    S.G (∑ i ∈ s, f i) n j E = coneSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.generator_smul_weight isWindowWeight.topPath 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, isWindowWeight p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat (S.generator_cone_flat_polar_fixed hE).1 ha fun i hi => S.generator_mem_cone (hf i hi) hj, Finset.sum_insert ha,
      S.generator_add_weight (hf a (Finset.mem_insert_self a s)) (isWindowWeight.sum2 hs) hj hE, ih hs]
theorem generator_box_complement_eq_partition (hE : Uniform2 E) : S.G (windowOne p) n n E ⊞₂ combined_hypotheses D n E = partitionValue W E := by
  obtain ⟨_, G⟩ := S.exists_stepLevel_relation hE
  refine G.left_unique ?_ (.gen .top)
  have hPartitionSplit : weighted_digit_sum_mem D n (low (windowOne p) n) E ⊞₂ combined_hypotheses D n E = partitionValue W E := by
    rw [combined_hypotheses, ← (weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low isWindowWeight_windowOne n) (fun _ => complement_weight_admissible) 1 hE).1, ← weighted_digit_sum_one (D := D) hE]
    exact DigitCombination.weighted_digit_sum_congr (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, indicator_add_complement]) E
  rw [← hPartitionSplit]
  exact .box (.gen (.jets isWindowWeight_windowOne le_rfl)) (.gen .combined_hypotheses)

private theorem le_of_le_add_eqv {x y y' z : LevelFunction W n} (hx : EquivariantPolarFamily x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, Uniform2 E → y E ⊞₂ y' E = z E) : Le x z :=
  app_le_app_iff.2 (approx_le_iff_shift_invariant.2 fun E hE => hz E hE ▸ ApproxShiftInvariant.box hx (hy.perm_apply_eq_of_fixes_torsion hE) (hy'.perm_apply_eq_of_fixes_torsion hE) (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 h) E hE))

theorem generator_mono (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.sub2 hγ.1.1
  refine le_of_le_add_eqv (S.up_symmetric hγ (hj.trans hj')) (S.up_symmetric hγ hj').eqv (S.up_symmetric diff hj').eqv (S.generator_mono_level hγ hj hj')
    fun E hE => ?_
  rw [← S.generator_add_weight hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem scaled_generator_box_complement (lam : ℝ≥0) (hE : Uniform2 E) :
    S.G (lam • windowOne p) n n E ⊞₂ lam • combined_hypotheses D n E = lam • partitionValue W E := by
  rw [S.generator_smul_weight isWindowWeight_windowOne lam le_rfl hE, ← smul_box, S.generator_box_complement_eq_partition hE]

theorem generator_le_smul_partition (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • partitionValue W E :=
  le_of_le_add_eqv (S.up_symmetric hγ hj) (S.up_symmetric (isWindowWeight_windowOne.smul lam) le_rfl).eqv ((complement_digit_sum_symmetric2 n).eqv.smul lam)
    (S.generator_mono hγ (isWindowWeight_windowOne.smul lam) (weight_le_smul_indicator hγ le) hj le_rfl) fun _ => S.scaled_generator_box_complement lam

private theorem cone_co (hγ : isWindowWeight p γ) (lam : ℝ≥0) : Cone (S.coneGenerators n E) (S.co γ lam n E) := by
  rw [co, ← S.generator_full_eq_scheme]
  exact (S.generator_mem_cone (supported_smul_indicator_sub hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem co_symmetric (hγ : isWindowWeight p γ) (lam : ℝ≥0) (n : ℕ) : EquivariantPolarFamily (S.co γ lam n) :=
  ⟨(S.symmetric2 _ n (supported_smul_indicator_sub hγ lam)).eqv.box ((complement_digit_sum_symmetric2 n).eqv.smul lam),
    fun _ hE => ((S.generator_cone_flat_polar_fixed hE).2 _ (S.cone_co hγ lam)).1⟩
theorem generator_box_co_eq_smul_partition (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hE : Uniform2 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • partitionValue W E := by
  rw [co, ← S.generator_full_eq_scheme, ← (S.generator_cone_flat_polar_fixed hE).1.box_assoc2 (S.generator_mem_cone hγ le_rfl) (S.generator_mem_cone (supported_smul_indicator_sub hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.generator_add_weight hγ (supported_smul_indicator_sub hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (weight_le_smul_indicator hγ le), S.scaled_generator_box_complement lam hE]
theorem gram_generator_co (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (S.G γ n j E) (S.co γ lam n E) = j * (lam * logIntegral p γ - logInner p γ γ) := by
  have add := (S.generator_cone_flat_polar_fixed hE).1.add _ (S.generator_mem_cone hγ le_rfl) _ (S.cone_co hγ lam) _ (S.generator_mem_cone hγ hj)
  rw [S.generator_box_co_eq_smul_partition hγ le hE, inner_smul_right2, inner_comm, S.gram_partition_generator hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem exists_common_flat_orthogonal_cone {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α x, Cone (S.coneGenerators n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.coneGenerators n (E α)) x → Cone (S.coneGenerators n (E α')) x' → pairing2 x x' = 0 := by
  obtain ⟨hComponents, ind⟩ := nondegenerate_family_iff.1 hE
  have one := fun α => S.generator_cone_flat_polar_fixed (hComponents α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := exists_common_flat_subcone ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    gram_eq_zero_of_indep (nondegenerate_pair_iff.1 (DigitCombination.nondegenerate_fin_two_iff_pair hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end Scheme2
end AuxiliaryTheory.CoordinateModels
