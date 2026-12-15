/- Reading edition
Compares ordinary and digitwise addition on coordinate pairs, then combines cancellation
and controlled approximation estimates to bound norms and asymptotic distances of
Frobenius lifts.
-/

module

public import P.PrimeCoordinates.I.InputCoordinatesAndPairingBox

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

abbrev digitCoordPair (p j a b : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := pair2 (inputCoord p j a) (inputCoord p j b)
def digitInputVar (p j a b : ℕ) [Fact p.Prime] : SampleDomain → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (digitsEquiv p (j + 1)) (digitsEquiv p (j + 1)) ∘ digitCoordPair p j a b
def coordinatePairCorrection (W : ResidueClosureModel p) (j m m' : ℕ) : W.M.F :=
  jointPartition W (pairIndexSet p j 0 1 ∪ pairIndexSet p j m m') (digitCoordPair p j 0 1) (digitCoordPair p j m m')
def digitPairCorrection (W : ResidueClosureModel p) (j m m' : ℕ) : W.M.F :=
  jointPartition W (pairIndexSet p j 0 1 ∪ pairIndexSet p j m m') (digitInputVar p j 0 1) (digitInputVar p j m m')
def shiftedPairModel (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • coordinatePairCorrection W j (2 * i + 2) (2 * i + 3)
def basePairPrefixSum (W : ResidueClosureModel p) (j : ℕ) : W.M.F := prefixPartitionSum W (j + 1) (inputCoord p j 0) ⊞₂ prefixPartitionSum W (j + 1) (inputCoord p j 1)

theorem digit_input_general_position {a b : ℕ} (h : a ≠ b) : GeneralPosition2 (pairIndexSet p j a b) (digitInputVar p j a b) :=
  (generalPosition_pair h).comp_bijective2 ((digitsEquiv p (j + 1)).prodCongr (digitsEquiv p (j + 1))).bijective
theorem digit_input_row_eq_weighted_sums (D : WeightedSupportSystem W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : vectorTimesRow (digitVectorSum D γ) (digitVectorSum D γ') (digitInputVar p j a b) =
    weightedDigitConeSum D (j + 1) γ (inputCoord p j a) ⊞₂ weightedDigitConeSum D (j + 1) γ' (inputCoord p j b) := by
  rw [vectorTimesRow, digitVectorSum, digitVectorSum]
  congr 2 <;> exact funext fun ω => (digitsEquiv p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem pair_coords_subset_initial {a b d : ℕ} (ha : a < d) (hb : b < d) : pairIndexSet p j a b ⊆ initialCoordSet (p ^ (j + 1)) evenEmbedding d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem nondegenerate_pair_add_left {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : SampleDomain → Γ} (h : Uniform2 (pair2 e e')) :
    Uniform2 (pair2 (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := nondegenerate_pair_iff.1 h
  have sh := Indep.shearMatrix u i fun z => Equiv.addRight z
  nondegenerate_pair_iff.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ targetFiltration : W.M.F}
theorem PairingBoxLowerBound.cancels_digitwise_sum_partition (R : PairingBoxLowerBound W j d Ξ targetFiltration) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Filtration2.CancelsOnSteps Ξ targetFiltration (partitionValue W (bracket2 1 1 (inputCoord p j a) (inputCoord p j b))) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  have u := (nondegenerate_pair_iff.1 (nondegenerate_combo_pair one_ne_zero 1 (generalPosition_pair (p := p) (j := j) hab).exists_uniform_multiplier_of_lifts)).1
  rw [← weighted_digit_sum_one (D := D) u]
  refine R.slotCompression D _ (fun _ => isAdmissibleWeight.const 1) _ u fun i hi ω ω' e => ?_
  rw [slot_digitLinearCombo _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem PairingBoxLowerBound.cancels_weighted_digit_sum (R : PairingBoxLowerBound W j d Ξ targetFiltration) (D : WeightedSupportSystem W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) {a : ℕ}
    (ha : a < d) : Filtration2.CancelsOnSteps Ξ targetFiltration (weightedDigitConeSum D (j + 1) γ (inputCoord p j a)) :=
  R.slotCompression D γ hγ _ (generalPosition_inputCoord a).exists_uniform_multiplier_of_lifts fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem PairingBoxLowerBound.controlledApprox_add_digitwise (R : PairingBoxLowerBound W j d Ξ targetFiltration) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    ControlledApprox Ξ (partitionValue W fun ω => inputCoord p j a ω + inputCoord p j b ω) (partitionValue W (bracket2 1 1 (inputCoord p j a) (inputCoord p j b))) := by
  have g := generalPosition_pair (p := p) (j := j) hab
  have on : ∀ {Z : SampleDomain → ZMod (p ^ (j + 1))}, determinedBy Z (digitCoordPair p j a b) → SupportedOn (pairIndexSet p j a b) (partitionValue W Z) := fun f =>
    g.supported_on_of_depends_on ((partitionElement_fixedByStabilizer (g.exists_uniform_multiplier_of_lifts.1.of_determined f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (determined_comp (digitCoordPair p j a b) fun x => x.1 + x.2))
    (on (determined_comp (digitCoordPair p j a b) fun x => (digitsEquiv p _).symm (1 • digitsEquiv p _ x.1 + 1 • digitsEquiv p _ x.2)))).trans
    (controlled_sum_partition hp g.exists_uniform_multiplier_of_lifts)

theorem PairingBoxLowerBound.controlledApprox_pair_and_cancels (R : PairingBoxLowerBound W j d Ξ targetFiltration) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : Invariant2 (digitCoordPair p j 0 1) u) (hb : Invariant2 (digitCoordPair p j 0 1) b) (hCancelB : Filtration2.CancelsOnSteps Ξ targetFiltration b)
    (controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) u b) (θ : ℝ≥0) :
    ControlledApprox Ξ (u ⊞₂ θ • coordinatePairCorrection W j m m') (b ⊞₂ θ • digitPairCorrection W j m m') ∧ Filtration2.CancelsOnSteps Ξ targetFiltration (b ⊞₂ θ • digitPairCorrection W j m m') := by
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  have g₁ := generalPosition_pair (p := p) (j := j) hm.2.2
  have hPairIndicesDisjoint : Disjoint (pairIndexSet p j 0 1) (pairIndexSet p j m m') := disjoint_pairIndexSet (by omega)
  have g := g₀.pair2 g₁ hPairIndicesDisjoint
  have cone := flat_cancels_on_steps R.of_equiv2
  let A : SampleDomain → _ := fun ω => digitCoordPair p j 0 1 ω + digitCoordPair p j m m' ω
  let A' : SampleDomain → _ := fun ω => digitInputVar p j 0 1 ω + digitInputVar p j m m' ω
  obtain ⟨hLeftNondegenerate2, -, iA⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_add_left (nondegenerate_pair_swap g.exists_uniform_multiplier_of_lifts))
  obtain ⟨hLeftNondegenerate, -, hPairIndependence⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_add_left (nondegenerate_pair_swap ((digit_input_general_position zero_ne_one).pair2 (digit_input_general_position hm.2.2) hPairIndicesDisjoint).exists_uniform_multiplier_of_lifts))
  simp only [add_comm (digitCoordPair p j m m' _)] at hLeftNondegenerate2 iA
  simp only [add_comm (digitInputVar p j m m' _)] at hLeftNondegenerate hPairIndependence
  replace hPairIndependence : Indep A' (digitCoordPair p j 0 1) := hPairIndependence.mono (fun _ _ e => e) fun _ _ e =>
    ((digitsEquiv p (j + 1)).prodCongr (digitsEquiv p (j + 1))).injective e
  have eA := partitionElement_pair_of_indep (W := W) (nondegenerate_prod_components hLeftNondegenerate2).2.2
  have hComboPairProperty : Uniform2 (pair2 (bracket2 1 1 (inputCoord p j 0) (inputCoord p j m)) (bracket2 1 1 (inputCoord p j 1) (inputCoord p j m'))) := by
    convert hLeftNondegenerate.comp (uniform_fibers_equiv ((digitsEquiv p (j + 1)).symm.prodCongr (digitsEquiv p (j + 1)).symm)) using 1
    funext ω
    simp [bracket2, digitInputVar]
  have eB := partitionElement_pair_of_indep (W := W) (nondegenerate_pair_iff.1 hComboPairProperty).2.2
  have hPartitionAdd : partitionValue W A' = partitionValue W (bracket2 1 1 (inputCoord p j 0) (inputCoord p j m)) ⊞₂ partitionValue W (bracket2 1 1 (inputCoord p j 1) (inputCoord p j m')) := by
    rw [← eB.1]
    refine partitionElement_eq_of_refines (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', bracket2, digitInputVar] using e
  have k₀ := R.cancels_digitwise_sum_partition (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.cancels_digitwise_sum_partition (a := 1) (by omega) hd.2 (by omega)
  have hSmulCancels : Filtration2.CancelsOnSteps Ξ targetFiltration (θ • partitionValue W A') := cone.smul θ _ (hPartitionAdd ▸ cone.box _ k₀ _ k₁)
  have n746359 : ControlledApprox Ξ (partitionValue W A) (partitionValue W A') := by
    rw [hPartitionAdd, show partitionValue W A = _ from eA.1]
    exact (gram_le_and_approx_box_of_approx R.of_equiv2 k₀ k₁ (R.controlledApprox_add_digitwise hp (by omega) hd.1 (by omega)) (R.controlledApprox_add_digitwise hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : ControlledApprox Ξ u b := by
    rw [ControlledApprox, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.supported_on_of_depends_on hu) (g₀.supported_on_of_depends_on hb)]
    exact controlled_approx_of_same_point
  have n₁ : ControlledApprox Ξ (u ⊞₂ θ • partitionValue W A) (b ⊞₂ θ • partitionValue W A') := (gram_le_and_approx_box_of_approx R.of_equiv2 hCancelB hSmulCancels nu (controlled_smul n746359 θ)).2 (by
    rw [inner_smul_right2, inner_smul_right2, inner_comm, inner_comm u, gram_eq_zero_of_indep iA (polar_partitionElement hLeftNondegenerate2.1) (partitionElement_fixedByStabilizer hLeftNondegenerate2.1) hu,
      gram_eq_zero_of_indep hPairIndependence (polar_partitionElement hLeftNondegenerate.1) (partitionElement_fixedByStabilizer hLeftNondegenerate.1) hb])
  set B := SignedDigitExpansion.copySupport (pairIndexSet p j 0 1 ∪ pairIndexSet p j m m')
  have hADetermined : determinedBy A (pair2 (digitCoordPair p j 0 1) (digitCoordPair p j m m')) := determined_comp (pair2 _ _) fun x => x.1 + x.2
  have hAPrimeDetermined : determinedBy A' (pair2 (digitCoordPair p j 0 1) (digitCoordPair p j m m')) :=
    determined_comp (pair2 _ _) fun x => Prod.map (digitsEquiv p _) (digitsEquiv p _) x.1 + Prod.map (digitsEquiv p _) (digitsEquiv p _) x.2
  have ou : B.On2 u := on_of_fixed g.is (hu.mono (fst_factors_through_pair _ _))
  have hOnB : B.On2 b := on_of_fixed g.is (hb.mono (fst_factors_through_pair _ _))
  have hOnPartitionA : B.On2 (partitionValue W A) := on_of_fixed g.is ((partitionElement_fixedByStabilizer hLeftNondegenerate2.1).mono hADetermined)
  have hOnPartition : B.On2 (partitionValue W A') := on_of_fixed g.is ((partitionElement_fixedByStabilizer hLeftNondegenerate.1).mono hAPrimeDetermined)
  have hBCancels : Filtration2.CancelsOnSteps Ξ targetFiltration (B.neg2 W) := by
    rw [copySupport_neg]
    exact R.neg _ (Finset.union_subset (pair_coords_subset_initial (by omega) (by omega)) (pair_coords_subset_initial hd.1 hd.2))
  have kt : Filtration2.CancelsOnSteps Ξ targetFiltration (B.top W) := by
    obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
    have hInputCoordCancels : ∀ a < d, Filtration2.CancelsOnSteps Ξ targetFiltration (partitionValue W (inputCoord p j a)) := fun a ha =>
      weighted_digit_sum_one (D := D) (generalPosition_inputCoord (p := p) (j := j) a).exists_uniform_multiplier_of_lifts ▸ R.cancels_weighted_digit_sum D (fun _ => isAdmissibleWeight.const 1) ha
    rw [g.is.top, (partitionElement_pair_of_indep (g₀.linear_independent_of_cover g₁ hPairIndicesDisjoint)).1, (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 g₀.exists_uniform_multiplier_of_lifts).2.2).1,
      (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 g₁.exists_uniform_multiplier_of_lifts).2.2).1]
    exact cone.box _ (cone.box _ (hInputCoordCancels 0 (by omega)) _ (hInputCoordCancels 1 (by omega))) _ (cone.box _ (hInputCoordCancels m hd.1) _ (hInputCoordCancels m' hd.2))
  have k₂ := cone.box _ hCancelB _ hSmulCancels
  rw [coordinatePairCorrection, digitPairCorrection, jointPartition, jointPartition, ← copySupport_neg, box_smul_assoc_of_on ou hOnPartitionA, box_smul_assoc_of_on hOnB hOnPartition]
  refine ⟨(gram_le_and_approx_box_of_approx R.of_equiv2 k₂ (cone.smul θ _ hBCancels) n₁ (controlled_refl _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ hBCancels)⟩
  have h₁ := gram_le_add_asymptotic_dist_mul_norm (x := u ⊞₂ θ • partitionValue W A) R.of_equiv2 k₂ kt
  have h₂ : _ + _ = _ := orthogonal_top_neg ((on_closed_subcone B).1.box _ ou _ ((on_closed_subcone B).1.smul θ _ hOnPartitionA))
  have h₃ : _ + _ = _ := orthogonal_top_neg ((on_closed_subcone B).1.box _ hOnB _ ((on_closed_subcone B).1.smul θ _ hOnPartition))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [inner_smul_right2, inner_smul_right2]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem shifted_pair_model_supported {u : W.M.F} (hu : Invariant2 (digitCoordPair p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    SupportedOn (pairIndexSet p j 0 1 ∪ pairIndexSet p j (2 * i + 2) (2 * i + 3)) (shiftedPairModel j θ u i) :=
  (supported_on_closed_subcone _).1.box _ (((generalPosition_pair zero_ne_one).supported_on_of_depends_on hu).mono Finset.subset_union_left) _
    ((supported_on_closed_subcone _).1.smul θ _
      (supported_on_joint (generalPosition_pair zero_ne_one) (generalPosition_pair (by omega)) (disjoint_pairIndexSet (by omega))))

theorem model_integral_le_pow (D : WeightedSupportSystem W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : Invariant2 (digitCoordPair p j 0 1) u)
    (controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) u (weightedDigitConeSum D (j + 1) γ (inputCoord p j 0) ⊞₂ weightedDigitConeSum D (j + 1) γ' (inputCoord p j 1)))
    (hξ : ξ = weightedDigitConeSum D (j + 1) (γ - fun _ _ => θ) (inputCoord p j 0) ⊞₂ weightedDigitConeSum D (j + 1) (γ' - fun _ _ => θ) (inputCoord p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ norm2 (prefixBarycenter (fun i => shiftedPairModel j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ norm2 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, SupportedOn (pairIndexSet p j 0 1) x →
        asymptoticDist (basePairPrefixSum W j) x ξ ≤ dist x (prefixBarycenter (fun i => shiftedPairModel j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := nondegenerate_pair_iff.1 g₀.exists_uniform_multiplier_of_lifts
  have data := (splitting_digitVectorSum (n := j + 1) D hγ θ).vectorTimesRow (splitting_digitVectorSum (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → ∀ i, isAdmissibleWeight p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).sub2 measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → ∀ i, isAdmissibleWeight p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have hInputVarXi : Invariant2 (digitCoordPair p j 0 1) ξ := hξ ▸ fixed_box_of_eqv (weighted_digit_sum_symmetric (pos hγ)).eqv (weighted_digit_sum_symmetric (pos hγ')).eqv g₀.exists_uniform_multiplier_of_lifts
  have hDigitEstimate := (weighted_digit_sum_add_split D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.exists_uniform_multiplier_of_lifts).1
  rw [split, split, ← hξ, ← digit_input_row_eq_weighted_sums D (γ ⊓ _)] at hDigitEstimate
  have hip : θ * pairing2 ξ (partitionValue W (digitInputVar p j 0 1)) ≤
      pairing2 ξ (vectorTimesRow (digitVectorSum D (γ ⊓ fun _ _ => θ)) (digitVectorSum D (γ' ⊓ fun _ _ => θ)) (digitInputVar p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → ∀ {L : SampleDomain → ZMod (p ^ (j + 1))}, Uniform2 L →
        pairing2 (weightedDigitConeSum D _ (γ - fun _ _ => θ) L) (weightedDigitConeSum D _ (fun _ _ => θ) L) =
          pairing2 (weightedDigitConeSum D _ (γ - fun _ _ => θ) L) (weightedDigitConeSum D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(weighted_digit_sum_linear_and_gram (pos hγ) (fun _ => isAdmissibleWeight.const θ) 1 hL).2.2, (weighted_digit_sum_linear_and_gram (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← inner_smul_right2, partitionElement_eq_of_refines (Z := digitInputVar p j 0 1) (Z' := digitCoordPair p j 0 1) (determined_comp _ _) fun _ _ e =>
        ((digitsEquiv p (j + 1)).prodCongr (digitsEquiv p (j + 1))).injective e,
      (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 g₀.exists_uniform_multiplier_of_lifts).2.2).1, smul_box, ← weighted_digit_sum_const D θ u₀, ← weighted_digit_sum_const D θ u₁, digit_input_row_eq_weighted_sums, hξ,
      (weighted_digit_sum_add_split D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.exists_uniform_multiplier_of_lifts).2,
      (weighted_digit_sum_add_split D (pos hγ) (pos hγ') (fun _ => isAdmissibleWeight.const θ) (fun _ => isAdmissibleWeight.const θ) g₀.exists_uniform_multiplier_of_lifts).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨norm2 (vectorTimesRow (digitVectorSum D ((fun _ _ => θ) - γ)) (digitVectorSum D ((fun _ _ => θ) - γ')) (digitInputVar p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, targetFiltration, R⟩ := exists_pairing_box_lower_bound W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.prefixBarycenter (digit_input_general_position zero_ne_one) (J := fun i => pairIndexSet p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => digit_input_general_position (by omega)) (fun i => disjoint_pairIndexSet (by omega)) (fun i i' h => disjoint_pairIndexSet (by omega))
    (hInputVarXi.mono fun _ _ e => ((digitsEquiv p (j + 1)).prodCongr (digitsEquiv p (j + 1))).injective e) hip N
  rw [← hDigitEstimate] at b₁ b₂
  have cone := flat_cancels_on_steps R.of_equiv2
  have step := fun i => R.controlledApprox_pair_and_cancels hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (fixed_box_of_eqv (weighted_digit_sum_symmetric hγ).eqv (weighted_digit_sum_symmetric hγ').eqv g₀.exists_uniform_multiplier_of_lifts)
    (cone.box _ (R.cancels_weighted_digit_sum D hγ (by omega)) _ (R.cancels_weighted_digit_sum D hγ' (by omega))) controlled_approx_of_same_point θ
  have d3 := norm_sq_add_asymptotic_dist_sq_le R.of_equiv2 (fun i => (step i).2) (fun i => (step i).1) N
  rw [prefix_congr (v := fun i => shiftedPairModel j θ u (m + i)) fun i hi => by rw [min_eq_left hi, shiftedPairModel],
    prefix_congr (u := fun i => _ ⊞₂ θ • digitPairCorrection W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, asymptotic_dist_nonneg _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [basePairPrefixSum, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.supported_on_of_depends_on hInputVarXi), add_assoc]
  exact (asymptotic_dist_triangle _ _ _ _).trans (add_le_add (asymptotic_dist_le_dist _ _ _) ((asymptotic_dist_triangle _ _ _ _).trans
    (add_le_add le_rfl ((asymptotic_dist_le_dist _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
