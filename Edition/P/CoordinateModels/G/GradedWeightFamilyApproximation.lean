/- Reading edition
Defines graded families through controlled spans, establishes their Gram and symmetry
properties and combines window families to approximate eligible weights in squared
logarithmic mean.
-/

module
public import P.CoordinateModels.W.WindowGeneratorGramFormula
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.GradedWeightFamilies
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ}

inductive WindowGeneratorRelation (D : WeightedSupportSystem W) (E : SampleDomain → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jets {η l : ℝ} (h : PrimeCoordinates.Orthogonal2 p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) {j : ℕ} (hj : j ≤ n) :
      WindowGeneratorRelation D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : WindowGeneratorRelation D E (partitionValue W E) (partitionValue W E)

structure StructuralData (D : WeightedSupportSystem W) (γ : ℝ → ℝ≥0) (X : ∀ j, LevelFunction W j) : Prop where
  weight3 : isAdmissibleWeight p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : SampleDomain → ZMod (p ^ n)⦄, Uniform2 E → Span (WindowGeneratorRelation D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, Uniform2 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : WeightedSupportSystem W} [W.IsDense] {E : SampleDomain → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, LevelFunction W j}

omit [W.IsDense] in
theorem up_self (x : LevelFunction W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => reduce_self _)

theorem gram_partition_low (hp : 7 ≤ p) (hE : Uniform2 E) (h : isAdmissibleWeight p γ) (hj : j ≤ n) :
    pairing2 (partitionValue W E) (low D n γ j E) = j * logIntegral p γ := by
  have one : partitionValue W E = low D n 1 n E := by
    rw [← weighted_digit_sum_one (D := D) hE]
    exact DigitCombination.weighted_digit_sum_congr (fun i hi => by simp [initialDigitWeights, hi]) E
  rw [one, gram_image_translated_image hp hE DigitCombination.is_admissible_weight_one h le_rfl, min_eq_right hj]
  simp [logInner, logIntegral]

variable (D) in
theorem exists_controlled_span_data (hp : 7 ≤ p) (hE : Uniform2 E) : ∃ targetFiltration, ControlledSpanData (prefixPartitionSum W n E) targetFiltration (DigitCombination.digitSumSet D E) (WindowGeneratorRelation D E) := by
  obtain ⟨targetFiltration, hOppositeOn, hPairingCancels⟩ := exists_opposite_orthogonal_on D hE
  have mass : ∀ {η l : ℝ} (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) {j : ℕ} (hj : j ≤ n),
      pairing2 (partitionValue W E) (low D n (windowIndicator η l) j E) = pairing2 (partitionValue W E) ((L.G j).up n E) := fun h L j hj => by
    rw [gram_partition_low hp hE (window_indicator_admissible _ _) hj, ((L.good j).up_properties h hj).2.2.2.2.1 E hE, logIntegral, h.window_indicator_moments.1]
  refine ⟨targetFiltration, hOppositeOn, DigitCombination.digitSumSet_flat hE, hPairingCancels, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | jets h hI L hj => exact low_mem2 (window_indicator_admissible _ _) _
    | top => exact ⟨_, fun _ => DigitCombination.is_admissible_weight_one, (weighted_digit_sum_one hE).symm⟩
  · cases hx with
    | jets h hI L hj => exact controlled_approx_window_low h L hj hE
    | top => exact ControlledApprox.refl2 _ _
  · cases hx with
    | jets h hI L hj =>
      cases hx' with
      | jets h' hI' L' hj' =>
        rw [gram_generators_eq h h' hI hI' L L' hj hj' hE, gram_image_translated_image hp hE (window_indicator_admissible _ _) (window_indicator_admissible _ _) hj]
      | top => rw [inner_comm, mass h L hj, inner_comm]
    | top =>
      cases hx' with
      | jets h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace StructuralData
variable (hp : 7 ≤ p) (F : StructuralData D γ X)
include hp F
theorem controlled_approx_of_same_point (hj : j ≤ n) (hE : Uniform2 E) : ControlledApprox (prefixPartitionSum W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_controlled_span_data D hp hE
  G.controlledApprox (F.span hj hE)
theorem inner_eq_integral_mul (F' : StructuralData D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((X j).up n E) ((X' j').up n E) = pairing2 (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := exists_controlled_span_data D hp hE
  G.gram_eq (F.span hj hE) (F'.span hj' hE)
theorem mass2 (hj : j ≤ n) (hE : Uniform2 E) : pairing2 (partitionValue W E) ((X j).up n E) = pairing2 (partitionValue W E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_controlled_span_data D hp hE
  G.gram_eq (.gen .top) (F.span hj hE)
theorem dist_eq2 (F' : StructuralData D γ' X') (hj : j ≤ n) (hE : Uniform2 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, ← inner_self, ← inner_self,
    F.inner_eq_integral_mul hp F hj hj hE, F'.inner_eq_integral_mul hp F' hj hj hE, F.inner_eq_integral_mul hp F' hj hj hE]
end StructuralData

theorem in_fixed_polar_of_controlled_digit_sum (hp : 7 ≤ p) (hE : Uniform2 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, isAdmissibleWeight p (δ i)) {x : W.M.F}
    (h : ControlledApprox (prefixPartitionSum W n E) x (weightedDigitConeSum D n δ E)) : InFixedPolar x := by
  simpa using (ControlledApprox.slotCompression hE (by omega) hδ h).1 0

theorem StructuralData.symmetric2 (hp : 7 ≤ p) (F : StructuralData D γ X) (hj : j ≤ n) : EquivariantPolarFamily ((X j).up n) :=
  ⟨(F.eqv j).comp (balanced_reduce hj), fun _ hE => in_fixed_polar_of_controlled_digit_sum hp hE (initial_digit_weights_admissible F.weight3 j) (F.controlled_approx_of_same_point hp hj hE)⟩

theorem graded_family_window_indicator {η l : ℝ} (h : PrimeCoordinates.Orthogonal2 p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) : StructuralData D (windowIndicator η l) L.G where
  weight3 := window_indicator_admissible η l
  span _ _ hj _ _ := .gen (.jets h hI L hj)
  eqv j := (L.good j).symmetric2.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := window_generator_shift h L i

theorem zero_family : StructuralData D 0 fun _ _ => 0 where
  weight3 := DigitCombination.zero_weight_admissible
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← DigitCombination.weighted_digit_sum_zero (D := D) hE]
      exact DigitCombination.weighted_digit_sum_congr (fun i _ => by simp [initialDigitWeights]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := action_zero g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem StructuralData.smul (F : StructuralData D γ X) (c : ℝ≥0) : StructuralData D (c • γ) fun j E => c • X j E where
  weight3 := F.weight3.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← DigitCombination.weighted_digit_sum_smul hE (initial_digit_weights_admissible F.weight3 j)]
      exact DigitCombination.weighted_digit_sum_congr (fun i _ => by simp [initialDigitWeights]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem tagged_slot_index_add {κ : ZMod (p ^ n)} {x x' y y' : LevelFunction W n} (hx : EquivariantPolarFamily x) (hx' : EquivariantPolarFamily x')
    (hxx : ∀ E, Uniform2 E → InFixedPolar (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : DigitCombination.TaggedSlotIndex κ x y) (s' : DigitCombination.TaggedSlotIndex κ x' y') :
    DigitCombination.TaggedSlotIndex κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have hAddRearrange : ∀ {L}, Uniform2 (pair2 L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1 hL
    exact (indep_product_formulas ind (hx.outputNode _ h₁) (hx'.outputNode _ h₁) (hxx _ h₁) (hx.eqv.perm_apply_eq_of_fixes_torsion h₁) (hx'.eqv.perm_apply_eq_of_fixes_torsion h₁) (hy.perm_apply_eq_of_fixes_torsion h₂)
      (hy'.perm_apply_eq_of_fixes_torsion h₂)).2.2.symm
  beta_reduce
  rw [hAddRearrange hE, hAddRearrange (DigitCombination.nondegenerate_shear2 hE κ), s E E' hE, s' E E' hE]

theorem StructuralData.box (hp : 7 ≤ p) (F : StructuralData D γ X) (F' : StructuralData D γ' X') : StructuralData D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : SampleDomain → ZMod (p ^ n)⦄, Uniform2 E →
      Span (WindowGeneratorRelation D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (weighted_digit_sum_linear_and_gram (initial_digit_weights_admissible F.weight3 j) (initial_digit_weights_admissible F'.weight3 j) 1 hE).1]
      exact DigitCombination.weighted_digit_sum_congr (fun i _ => by by_cases hi : i < j <;> simp [initialDigitWeights, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    weight3 := F.weight3.add F'.weight3
    span := span
    eqv j g E hE := by rw [smul_box2, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := tagged_slot_index_add (F.symmetric2 hp hj) (F'.symmetric2 hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := exists_controlled_span_data D hp hE
        in_fixed_polar_of_controlled_digit_sum hp hE (initial_digit_weights_admissible (F.weight3.add F'.weight3) j) (G.controlledApprox (span hj hE)))
      (F.symmetric2 hp hj').eqv (F'.symmetric2 hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem exists_graded_family_approx (hp : 7 ≤ p) (h : isWindowWeight p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, StructuralData D γ' X ∧ logDistSq p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := exists_window_combination_approx hp h hε
  obtain ⟨X, F⟩ : ∃ X, StructuralData D (∑ i, c i • windowIndicator (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, StructuralData D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, zero_family⟩ fun i _ => ?_
    obtain ⟨L⟩ := exists_lp_isometry_of_opposite_pairs (D := D) (par i).1
    exact ⟨_, (graded_family_window_indicator (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end AuxiliaryTheory.CoordinateModels.GradedWeightFamilies
