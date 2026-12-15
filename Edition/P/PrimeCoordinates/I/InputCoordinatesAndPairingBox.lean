/- Reading edition
Defines even input coordinates and their index pairs, shows these are in general position
and pairwise disjoint, and constructs an opposite pair realizing a pairing box lower
bound.
-/

module

public import P.PrimeCoordinates.W.WeightedDigitSumLinearity
public import P.PrimeCoordinates.E.EventualGramEqualityAndConeTransport

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem nondegenerate_unit_matrix_transform {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : SampleDomain → R} (h : Uniform2 (pair2 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : Uniform2 (pair2 (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (nondegenerate_comp_bijective (nondegenerate_fin_two h) bij).comp (uniform_fibers_equiv (finTwoArrowEquiv R))

section GaussianRayAgreement
variable [W.IsDense] (D : WeightedSupportSystem W) {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
theorem controlled_approx_prefix_sum_of_unit (hp : 3 ≤ p) (h : Uniform2 (pair2 E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) :
    ControlledApprox (prefixPartitionSum W (j + 1) E₁ ⊞₂ prefixPartitionSum W (j + 1) E₂)
      (weightedDigitConeSum D (j + 1) γ (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ weightedDigitConeSum D (j + 1) γ' (ratio_scalar_descends (g 1) ![E₁, E₂]))
      (weightedDigitConeSum D (j + 1) γ (bracket2 (slotCompression p 0 (g 0 0)) (slotCompression p 0 (g 0 1)) E₁ E₂) ⊞₂
        weightedDigitConeSum D (j + 1) γ' (bracket2 (slotCompression p 0 (g 1 0)) (slotCompression p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 (nondegenerate_unit_matrix_transform h hg)
  have hGammaPair : ∀ α i, isAdmissibleWeight p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := chart2 (D := D) (nondegenerate_fin_two h) g hg ![γ, γ'] hGammaPair
    (fun α => weightedDigitConeSum D (j + 1) (![γ, γ'] α) (ratio_scalar_descends (g α) ![E₁, E₂]))
    (fun α => (weighted_digit_sum_symmetric (hGammaPair α)).eqv.perm_apply_eq_of_fixes_torsion ((Fin.forall_fin_two (p := fun α => Uniform2 (ratio_scalar_descends (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => controlled_refl _ _) hp
  rw [familyPrefixPartitionSum, finsetBoxSum_split_pair, finsetBoxSum_split_pair, finsetBoxSum_split_pair] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (coneSum (Finset.range (j + 1)) fun i => D.fibre_interp_indicator_eq_box_add (γ i) (digitLinearCombination i (g α) ![E₁, E₂])) =
      weightedDigitConeSum D (j + 1) γ (bracket2 (slotCompression p 0 (g α 0)) (slotCompression p 0 (g α 1)) E₁ E₂) := fun α γ => finsetBoxSum_congr fun i hi => by
    rw [slot_digitLinearCombo _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [digitLinearCombination, ratio_scalar_descends]
  rwa [e, e] at this

theorem controlled_sum_partition (hp : 3 ≤ p) (h : Uniform2 (pair2 E₁ E₂)) : ControlledApprox (prefixPartitionSum W (j + 1) E₁ ⊞₂ prefixPartitionSum W (j + 1) E₂)
    (partitionValue W fun ω => E₁ ω + E₂ ω) (partitionValue W (bracket2 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : slotCompression p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨two_le_prime_pow_succ p j⟩
    simp [slotCompression, ZMod.val_one]
  have zero : slotCompression p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [slotCompression]
  obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 (nondegenerate_unit_matrix_transform h hg)
  have := controlled_approx_prefix_sum_of_unit D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => isAdmissibleWeight.const 1) fun _ => isAdmissibleWeight.const 0
  have e : bracket2 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [bracket2]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [weighted_digit_sum_zero D u', weighted_digit_sum_zero D (nondegenerate_pair_iff.1 h).2.1, box_zero, box_zero, weighted_digit_sum_one u,
    weighted_digit_sum_one (nondegenerate_pair_iff.1 (nondegenerate_combo_pair one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [ratio_scalar_descends]
end GaussianRayAgreement

abbrev evenPairIndex (p j l : ℕ) : CoordSlot := digitIndex (p ^ (j + 1)) (evenEmbedding l)
abbrev inputCoord (p j l : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenLinearForm (basisVector l : LevelVector p j)
def pairIndexSet (p j a b : ℕ) : Finset CoordSlot := {evenPairIndex p j a} ∪ {evenPairIndex p j b}

omit [Fact p.Prime] in
theorem evenPairIndex_inj {a b : ℕ} : evenPairIndex p j a = evenPairIndex p j b ↔ a = b :=
  ⟨fun h => evenEmbedding.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem inputCoord_eq_coord (l : ℕ) : inputCoord p j l = coord2 _ (evenEmbedding l) := linear_form_single_one _ l
theorem reduce_coeffs_basis (l : ℕ) : reduceCoeffs (basisVector l : LevelVector p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨two_le_prime_pow_succ p j⟩
  simp [reduceCoeffs, slotCompression, ZMod.val_one]
theorem reduceCoeffs_basis_ne_zero (l : ℕ) : reduceCoeffs (basisVector l : LevelVector p j) ≠ 0 := by simp [reduce_coeffs_basis]
theorem generalPosition_inputCoord (l : ℕ) : GeneralPosition2 {evenPairIndex p j l} (inputCoord p j l) :=
  ⟨nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero l), inputCoord_eq_coord (p := p) (j := j) l ▸ singleton_copySupport_is_coord (two_le_prime_pow_succ p j) _⟩
theorem generalPosition_pair {a b : ℕ} (h : a ≠ b) : GeneralPosition2 (pairIndexSet p j a b) (pair2 (inputCoord p j a) (inputCoord p j b)) :=
  (generalPosition_inputCoord a).pair2 (generalPosition_inputCoord b) (by simpa [evenPairIndex_inj] using h)
omit [Fact p.Prime] in
theorem disjoint_pairIndexSet {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (pairIndexSet p j a b) (pairIndexSet p j c d) := by
  simp only [pairIndexSet, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, evenPairIndex_inj]
  tauto

structure PairingBoxLowerBound (W : ResidueClosureModel p) (j d : ℕ) (Ξ targetFiltration : W.M.F) : Prop where
  of_equiv2 : Filtration2.IsOpposite Ξ targetFiltration
  inv : ∀ x : W.M.F, GloballyFixed x → Filtration2.CancelsOnSteps Ξ targetFiltration x ∧ pairing2 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, SupportedOn (pairIndexSet p j a b) x → SupportedOn (pairIndexSet p j a b) y →
    asymptoticDist Ξ x y = asymptoticDist (prefixPartitionSum W (j + 1) (inputCoord p j a) ⊞₂ prefixPartitionSum W (j + 1) (inputCoord p j b)) x y
  slotCompression : ∀ (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, isAdmissibleWeight p (γ i)) → ∀ L, Uniform2 L →
    (∀ i < j + 1, determinedBy (slotCompression p i ∘ L) fun ω (α : Fin d) => slotCompression p i (inputCoord p j α ω)) →
    Filtration2.CancelsOnSteps Ξ targetFiltration (weightedDigitConeSum D (j + 1) γ L)
  neg : ∀ I ⊆ initialCoordSet (p ^ (j + 1)) evenEmbedding d, Filtration2.CancelsOnSteps Ξ targetFiltration (indexElement W I)

variable [W.IsDense]
theorem inFixedPolar_and_fixed_prefix {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : InFixedPolar (prefixPartitionSum W n E) ∧ Invariant2 E (prefixPartitionSum W n E) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  obtain ⟨E', -, i⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks i.symm
  exact (digit_sums_opposite_and_cancel (D := D) hE hB).2.1

theorem exists_pairing_box_lower_bound (W : ResidueClosureModel p) [W.IsDense] (j d : ℕ) : ∃ Ξ targetFiltration, PairingBoxLowerBound W j d Ξ targetFiltration := by
  have hE : Uniform2 fun ω (α : Fin d) => inputCoord p j α ω := nondegenerate_generator_family (1 : LinearGroup p j) Fin.valEmbedding
  have hB : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).Is fun ω (α : Fin d) => inputCoord p j α ω := by
    simpa only [inputCoord_eq_coord] using initial_coords_is_copySupport evenEmbedding (two_le_prime_pow_succ p j) d
  obtain ⟨targetFiltration, of_equiv2, hEAux, hBAux, -, slotCompression⟩ := exists_digitSum_opposite (W := W) hE hB
  have hInputCoordFixed : ∀ l, InFixedPolar (prefixPartitionSum W (j + 1) (inputCoord p j l)) ∧ Invariant2 (inputCoord p j l) (prefixPartitionSum W (j + 1) (inputCoord p j l)) := fun l =>
    inFixedPolar_and_fixed_prefix (generalPosition_inputCoord l).exists_uniform_multiplier_of_lifts
  have hNondegAll2 : ∀ (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, isAdmissibleWeight p (γ i)) → ∀ L, Uniform2 L →
      (∀ i < j + 1, determinedBy (PrimeCoordinates.slotCompression p i ∘ L) fun ω (α : Fin d) => PrimeCoordinates.slotCompression p i (inputCoord p j α ω)) →
      Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) fun α : Fin d => inputCoord p j α) targetFiltration (weightedDigitConeSum D (j + 1) γ L) := fun D γ hγ L hL h =>
    (flat_cancels_on_steps of_equiv2).coneSum fun i hi => slotCompression i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).perm_apply_eq_of_fixes_torsion (hL.comp (balanced_digit (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, targetFiltration, of_equiv2, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, hNondegAll2, fun I hI => ?_⟩
  · have := cancellation_and_gram_of_invariant of_equiv2 ⟨hEAux.1, hEAux.2.finitely_supported⟩ ⟨hBAux.1, hBAux.2.finitely_supported⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, hFamilySpec⟩ := exists_flatSubcone_of_indep (nondegenerate_family_iff.1 hE).2 fun α : Fin d => hInputCoordFixed α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : IsBoxCone 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have hFinBNeA : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using hFinBNeA), Finset.insert_erase (Finset.mem_univ _)]
    rw [familyPrefixPartitionSum, e, finset_box_sum_insert_of_flat flat (by simp [s, hFinBNeA.symm]) fun i _ => mem i,
      finset_box_sum_insert_of_flat flat (by simp [s]) fun i _ => mem i,
      ← flat.box_assoc2 (mem _) (mem _) (cone.coneSum fun i _ => mem i)]
    refine asymptoticDist_box_disjoint (J := s.image fun α : Fin d => evenPairIndex p j α) ?_ (hFamilySpec _ (cone.coneSum fun i _ => mem i))
      ((supported_on_closed_subcone _).1.coneSum fun α hα => ((generalPosition_inputCoord α).supported_on_of_depends_on (hInputCoordFixed α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((supported_on_closed_subcone _).1.box _ (((generalPosition_inputCoord a).supported_on_of_depends_on (hInputCoordFixed a).2).mono Finset.subset_union_left) _
        (((generalPosition_inputCoord b).supported_on_of_depends_on (hInputCoordFixed b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [evenPairIndex_inj, s, Fin.ext_iff]
  · obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
    have all : Filtration2.CancelsOnSteps _ targetFiltration (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := (of_equiv2.compatible_iff_inner_add_eq_zero _).2 (by
      rw [← copySupport_neg, ← MetricCone.Orthogonal2.inner_box_of_compatible (neg_box_top2 _) (orthogonal_top_neg hEAux.2).symm (orthogonal_top_neg hBAux.2).symm, of_equiv2,
        inner_zero_right2])
    have step : ∀ J ⊆ initialCoordSet (p ^ (j + 1)) evenEmbedding d, Disjoint I J →
        Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) fun α : Fin d => inputCoord p j α) targetFiltration (indexElement W (I ∪ J)) →
        Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) fun α : Fin d => inputCoord p j α) targetFiltration (indexElement W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(generalPosition_inputCoord (p := p) (j := j) l).indexElement_eq_box_union (by simp [hn, hd.1]), ← weighted_digit_sum_one (D := D) (generalPosition_inputCoord l).exists_uniform_multiplier_of_lifts]
        refine (flat_cancels_on_steps of_equiv2).box _ (hNondegAll2 D _ (fun _ => isAdmissibleWeight.const 1) _ (generalPosition_inputCoord l).exists_uniform_multiplier_of_lifts
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
