/- Reading edition
Builds the cone spanned by tower generators, window digit sums and the top element, shows
it is flat and fixed, and computes Gram values of weighted generator sums via min-index
variance formulas.
-/

module

public import P.PrimeCoordinates.W.WindowIndicatorDigitSums
public import P.PrimeCoordinates.F.FlatSpanOfControlledApproximations

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitCombination
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive TowerGeneratorRelation (T : ∀ l : Λ, IntervalDimensionModel D n η l) (E : SampleDomain → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jets (l : Λ) {j : ℕ} (hj : j ≤ n) : TowerGeneratorRelation T E ((T l).G j E) (weightedDigitConeSum D n (prefixWindowWeight η l j) E)
  | combined_hypotheses : TowerGeneratorRelation T E (complementWindowLevel D n η Λ E) (complementWindowLevel D n η Λ E)
  | top : TowerGeneratorRelation T E (partitionValue W E) (partitionValue W E)
def cone2 (T : ∀ l : Λ, IntervalDimensionModel D n η l) (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (TowerGeneratorRelation T E) x y}
structure SeparatedWindows (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, Orthogonal2 p η l
  hDisjoint7 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l'

variable (T : ∀ l : Λ, IntervalDimensionModel D n η l) (E : SampleDomain → ZMod (p ^ n))
theorem generator_mem_cone2 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ cone2 T E := ⟨_, .gen (.jets l hj)⟩
theorem top_mem2 : partitionValue W E ∈ cone2 T E := ⟨_, .gen .top⟩
theorem span_weightedGeneratorSum (a : Λ × Fin n → ℝ≥0) : Span (TowerGeneratorRelation T E) (weightedGeneratorSum T a E)
    (coneSum Finset.univ fun q => a q • weightedDigitConeSum D n (prefixWindowWeight η q.1 (q.2 + 1)) E) :=
  Span.coneSum fun q _ => .smul _ (.gen (.jets q.1 q.2.2))
theorem convex_combination_mem_Icc (a : Λ × Fin n → ℝ≥0) : weightedGeneratorSum T a E ∈ cone2 T E := ⟨_, span_weightedGeneratorSum T E a⟩

variable [W.IsDense] {E} (hE : Uniform2 E)
include hE
omit T in
theorem digit_combination_fixed_by_stabilizer : Invariant2 E (complementWindowLevel D n η Λ E) := (weighted_digit_sum_symmetric fun _ => complementWindow_admissible).eqv.perm_apply_eq_of_fixes_torsion hE
theorem TowerGeneratorRelation.perm_apply_eq_of_fixes_torsion {T : ∀ l : Λ, IntervalDimensionModel D n η l} {x y : W.M.F} (h : TowerGeneratorRelation T E x y) : Invariant2 E x := by
  cases h with
  | jets l hj => exact ((T l).up_symmetric _ hj).eqv.perm_apply_eq_of_fixes_torsion hE
  | combined_hypotheses => exact digit_combination_fixed_by_stabilizer hE
  | top => exact partitionElement_fixedByStabilizer hE.1

theorem gram_generator_nonneg (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : Invariant2 E u) : 0 ≤ pairing2 ((T l).G j E) u :=
  gram_nonneg_of_le_self ((T l).up_symmetric j hj) ((T l).generator_mono j j le_rfl hj) hE (hu.fixed_by_finite_coord_stabilizer hE.1)
theorem gram_generators_lower_bound (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * dyadicScale η ≤ pairing2 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := gram_lower_of_approx_shift (ϱ := 1) ((T l).up_symmetric j hn) (by simpa using (T l).generator_le_smul_partition j hn) hE.1 (f := id) hE
    (((T l).up_symmetric j' hj').eqv.perm_apply_eq_of_fixes_torsion hE) (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 ((T l).generator_mono j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).gram_partition_generator j hn E hE).2] at this

variable {T} (h : SeparatedWindows p η Λ)
include h
private theorem gram_digit_le_generator (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : TowerGeneratorRelation T E x y) :
    pairing2 (weightedDigitConeSum D n (prefixWindowWeight η l j) E) y ≤ pairing2 ((T l).G j E) x := by
  have fix := hx.perm_apply_eq_of_fixes_torsion hE
  cases hx with
  | combined_hypotheses => exact (gram_lowWindow_complement hE l.2 hj).trans_le (gram_generator_nonneg T hE l hj fix)
  | top => rw [gram_lowWindow_top hE (h.par l l.2) hj, inner_comm, ((T l).gram_partition_generator j hj E hE).1]
  | @jets l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with hLe12 | hLe12
      · exact (gram_lowWindow_nested hE (h.par l l.2) hLe12 hj').trans_le (gram_generators_lower_bound T hE l hLe12 hj')
      · rw [inner_comm, inner_comm ((T l).G j E)]
        exact (gram_lowWindow_nested hE (h.par l l.2) hLe12 hj).trans_le (gram_generators_lower_bound T hE l hLe12 hj)
    · exact (gram_translated_images hE h.hDisjoint7 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (gram_generator_nonneg T hE l hj fix)

private theorem gram_rel_mono {x y x' y' : W.M.F} (hx : TowerGeneratorRelation T E x y) (hx' : TowerGeneratorRelation T E x' y') : pairing2 y y' ≤ pairing2 x x' := by
  cases hx with
  | jets l hj => exact gram_digit_le_generator hE h l hj hx'
  | combined_hypotheses =>
    cases hx' with
    | jets l hj => rw [inner_comm, inner_comm (complementWindowLevel D n η Λ E)]; exact gram_digit_le_generator hE h l hj .combined_hypotheses
    | combined_hypotheses => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | jets l hj => rw [inner_comm, inner_comm (partitionValue W E)]; exact gram_digit_le_generator hE h l hj .top
    | combined_hypotheses => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem exists_controlled_span_data : ∃ targetFiltration, ControlledSpanData (prefixPartitionSum W n E) targetFiltration (digitSumSet D E) (TowerGeneratorRelation T E) ∧
    ∀ u : W.M.F, GloballyFixed u → Filtration2.CancelsOnSteps (prefixPartitionSum W n E) targetFiltration u ∧ pairing2 (prefixPartitionSum W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨of_equiv2, hOpposite, hCancel, eval_pairing_cancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  refine ⟨oppositeDigitSum W n B E, ⟨of_equiv2, digitSumSet_flat hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => gram_rel_mono hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact eval_pairing_cancels γ hγ
  · cases hx with
    | jets l hj => exact ⟨_, is_admissible_weight_prefix_window l _, rfl⟩
    | combined_hypotheses => exact ⟨_, fun _ => complementWindow_admissible, rfl⟩
    | top => exact ⟨_, fun _ => is_admissible_weight_one, (weighted_digit_sum_one hE).symm⟩
  · cases hx with
    | jets l hj => exact (T l).generator_controlled_by_digit_sum _ hj E hE
    | combined_hypotheses => exact ControlledApprox.refl2 _ _
    | top => exact ControlledApprox.refl2 _ _
  · have := cancellation_and_gram_of_invariant of_equiv2 ⟨hOpposite.1, hOpposite.2.finitely_supported hE.1⟩ ⟨hCancel.1, hCancel.2.finitely_supported⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem cone_flat : FlatSubcone (cone2 T E) :=
  let ⟨_, G, _⟩ := exists_controlled_span_data T hE h
  G.flatSubcone_domain

theorem mem_cone_polar_and_fixed {x : W.M.F} (hx : x ∈ cone2 T E) : InFixedPolar x ∧ Invariant2 E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := exists_controlled_span_data T hE h
  refine ⟨?_, hx.left_mem (stabilizer_fixed_closed_subcone E).1 fun _ _ hS => hS.perm_apply_eq_of_fixes_torsion hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.combine_mem hx
  simpa using (G.controlledApprox hx).outputNode G.of_equiv2 (G.eval_pairing_cancels _ (G.combine_mem hx)) ((weighted_digit_sum_symmetric hγ).outputNode E hE) inv 0

variable (T)
theorem gram_generators_eq (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    pairing2 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * dyadicScale η else 0 := by
  obtain ⟨_, G, -⟩ := exists_controlled_span_data T hE h
  rw [G.gram_eq (.gen (.jets l hj)) (.gen (.jets l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with hLe12 | hLe12
    · rw [gram_lowWindow_nested hE (h.par l l.2) hLe12 hj', min_eq_left hLe12]
    · rw [inner_comm, gram_lowWindow_nested hE (h.par l l.2) hLe12 hj, min_eq_right hLe12]
  · exact gram_translated_images hE h.hDisjoint7 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem box_generators_complement_eq_top : coneSum Finset.univ (fun l => (T l).G n E) ⊞₂ complementWindowLevel D n η Λ E = partitionValue W E := by
  obtain ⟨_, G, -⟩ := exists_controlled_span_data T hE h
  refine G.left_unique ?_ (.gen .top)
  rw [← box_lowWindows_complement_eq_top (D := D) hE h.hDisjoint7]
  exact .box (Span.coneSum fun l _ => .gen (.jets l le_rfl)) (.gen .combined_hypotheses)

theorem weightedGeneratorSum_controlled (a : Λ × Fin n → ℝ≥0) : ControlledApprox (prefixPartitionSum W n E) (weightedGeneratorSum T a E)
    (weightedDigitConeSum D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • windowIndicator η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := exists_controlled_span_data T hE h
  have := G.controlledApprox (span_weightedGeneratorSum T E a)
  simp only [← weighted_digit_sum_smul hE (is_admissible_weight_prefix_window _ _)] at this
  rw [box_sum_weighted_digit_sums hE _ (γ := fun q : Λ × Fin n => a q • prefixWindowWeight η q.1 (q.2 + 1)) fun q i =>
    (is_admissible_weight_prefix_window _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, prefixWindowWeight, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem smul_generator_mem_cone (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ cone2 T E :=
  (cone_flat T hE h).smul _ _ (generator_mem_cone2 T E q.1 q.2.2)
theorem weightedGeneratorSum_add (a b : Λ × Fin n → ℝ≥0) : weightedGeneratorSum T (a + b) E = weightedGeneratorSum T a E ⊞₂ weightedGeneratorSum T b E := by
  rw [weightedGeneratorSum, weightedGeneratorSum, weightedGeneratorSum,
    ← (cone_flat T hE h).finsetBoxSum_box (fun q _ => smul_generator_mem_cone T hE h a q) fun q _ => smul_generator_mem_cone T hE h b q]
  exact finsetBoxSum_congr fun q _ => (smul_box_smul_same _ _ _).symm
theorem weightedGeneratorSum_single {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    weightedGeneratorSum T a E = a q • (T q.1).G (q.2 + 1) E :=
  (cone_flat T hE h).finsetBoxSum_eq_single (Finset.mem_univ q) (smul_generator_mem_cone T hE h a q) fun q' _ e => by
    rw [ha q' e, MetricCone.zero_smul2]
theorem gram_digit_combination_eq_sum {z : W.M.F} (hz : z ∈ cone2 T E) (a : Λ × Fin n → ℝ≥0) :
    pairing2 z (weightedGeneratorSum T a E) = ∑ l, ∑ j, a (l, j) * pairing2 z ((T l).G (j + 1) E) := by
  rw [weightedGeneratorSum, (cone_flat T hE h).sum_inner_le_inner_finset_box_sum hz fun q _ => smul_generator_mem_cone T hE h a q, Fintype.sum_prod_type]
  simp only [inner_smul_right2]
theorem gram_weightedGeneratorSums (a b : Λ × Fin n → ℝ≥0) : pairing2 (weightedGeneratorSum T a E) (weightedGeneratorSum T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η := by
  rw [inner_comm, gram_digit_combination_eq_sum T hE h (convex_combination_mem_Icc T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_comm, gram_digit_combination_eq_sum T hE h (generator_mem_cone2 T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [gram_generators_eq T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [gram_generators_eq T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem gram_weightedGeneratorSum_top (a : Λ × Fin n → ℝ≥0) :
    pairing2 (weightedGeneratorSum T a E) (partitionValue W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * dyadicScale η := by
  rw [inner_comm, gram_digit_combination_eq_sum T hE h (top_mem2 T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).gram_partition_generator _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem weightedGeneratorSum_symmetric (a : Λ × Fin n → ℝ≥0) : EquivariantPolarFamily (weightedGeneratorSum T a) where
  eqv g E hE := by
    rw [weightedGeneratorSum, smul_finset_box_sum]
    exact finsetBoxSum_congr fun q _ => by rw [smul_comm, ((T q.1).up_symmetric _ q.2.2).eqv g E hE]
  outputNode E hE := (mem_cone_polar_and_fixed hE h (convex_combination_mem_Icc T E a)).1

omit [W.IsDense] hE h
theorem digit_combination_zero (E : SampleDomain → ZMod (p ^ n)) : weightedGeneratorSum T 0 E = 0 := finsetBoxSum_zero fun _ _ => MetricCone.zero_smul2 _
theorem weighted_sum_smul (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) : weightedGeneratorSum T (t • a) E = t • weightedGeneratorSum T a E := by
  rw [weightedGeneratorSum, weightedGeneratorSum, smul_finset_box_sum2]
  exact finsetBoxSum_congr fun q _ => mul_smul _ _ _
theorem weightedGeneratorSum_unit_mul (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    weightedGeneratorSum T a (fun ω => β * E ω) = weightedGeneratorSum T a E :=
  finsetBoxSum_congr fun q _ => by rw [(T q.1).generator_unit_invariant _ q.2.2 β E hE]
theorem weightedGeneratorSum_congr_mod (a : Λ × Fin n → ℝ≥0) {E E' : SampleDomain → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    weightedGeneratorSum T a E = weightedGeneratorSum T a E' :=
  finsetBoxSum_congr fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, MetricCone.zero_smul2, MetricCone.zero_smul2]
    · rw [(T q.1).G_eq_of_congr _ q.2.2 E E' (e q.1 q.2 h0)]

end AuxiliaryTheory.PrimeCoordinates.DigitCombination
