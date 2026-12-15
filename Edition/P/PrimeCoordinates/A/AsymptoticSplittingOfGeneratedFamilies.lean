/- Reading edition
Uses sums of intersection valuations to bound the eventual distance between later graded
evaluations and splits of earlier evaluations with piecewise shifts.
-/

module

public import P.PrimeCoordinates.F.FrobeniusIterationAndSplitComparison
public import P.PrimeCoordinates.S.ShiftedGridsAndDigitRefinement

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : Filtration2.IsOpposite α α') {ϱ : ℕ}

def gradedIntersectionValSum (ϱ f : ℕ) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 K p) M) (i : ℕ) : ℝ :=
  intersectionValSum (fun n => (primePowerCell p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (ApproximableFamily.gradedJetMap (f + i) (0 : K) (primePowerCell p h (f + i) 0 ϱ) x)

theorem dist_split_le_intersection_sum_error {I : Type} [Fintype I] {e c : LocalModels.CellDecomposition M}
    {Γ Γ₀ Γ₁ : Set ℝ} (C : GaussianRayAgreement e α α' ϱ Γ I)
    (h₁ : Filtration2.CancelsOnSteps e.z e.z' α) (h₂ : Filtration2.CancelsOnSteps e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : GluedAlongPieces e c fun m => primePowerCell p h (f + i) (τ m) ϱ) {X : SaturatedFamily M}
    (hX : X.HasFiniteDegree) (hXe : ∀ u : M.toSubmoduleModel.endomorphismAlgebra, (∀ S,
        Filtration2.IsCellSplit e.z e.z' S → S.mapEnd u ≤ S) →
      ∀ q, (X.b q).mapEnd u ≤ X.b q)
    (g₀ : exists_bounded_coeffs_det_ne_zero (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, exists_bounded_coeffs_det_ne_zero
        (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : exists_bounded_coeffs_det_ne_zero (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β :
        ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.le_ack_five_factorial_add Γ₀ δ₀)) ≤ β) (b₁ :
        val (C.E (C.le_ack_five_factorial_add Γ₁ δ₁)) ≤ β) :
    ValuedLattice.dist2 (ApproximableFamily.gradedJetMap (f + i') (0 : K) (primePowerCell p h (f + i') 0 ϱ)
        (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))
      ((primePowerCell p h (f + i') 0 ϱ).cellClosure Unit (ApproximableFamily.gradedJetMap (f + i) (0 :
          K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (gradedIntersectionValSum h ϱ f (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) i' -
            gradedIntersectionValSum h ϱ f (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hChainLe := (prime_pow_grid_subset p f i₀).trans g₀
  have hx := C.abs_floor_prime_pow_mul_le (p := p) f
  have hRepresents := C.represents_prime_pow_digit_expansion h h₁ h₂ f i₀ (g₀.trans s₀)
  have hRepresentsI := C.represents_prime_pow_digit_expansion h h₁ h₂ f i' g'
  have hZeroCase := C.represents_shifted_floor h h₁ h₂ f zero (hChainLe.trans s₀)
  have rep := C.represents_of_piecewise_gradings hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.represents_shifted_floor h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, hDigitSpec⟩ := C.exists_represented_grading fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + cappedFractFloor (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have hApproxGen : ValuedLattice.dist2 (ApproximableFamily.gradedJetMap (f + i) (0 : K) d (ApproximableFamily.gen
      (FrobeniusData.iterateFrobenius2 K p) f X hX))
      (ApproximableFamily.gradedJetMap (f + i) (0 : K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2
          K p) f X hX)) ≤ 4 * val (C.E (C.le_ack_five_factorial_add Γ₀ δ₀)) := by
    rw [generated_eval_zero_eq_pull_jets, generated_eval_zero_eq_pull_jets]
    refine C.gradedJetSpace_dist_le_four_dim hDigitSpec rep (fun k hk => ?_) _ (by rw [det_chartMatrix]; exact one_ne_zero)
    rw [← C.floor_eq_mul_add_digit_off_boundary hN (pos i) (hτ _) hChainLe hδ₀ hk]
    congr 1
    push_cast; ring
  have hScaledFloor : C.IsFiberStable C.m (C.weightedJetProjection (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f)
      (X.jets (chartMatrix (0 : K)) _)) :=
    ProjectionDecomposition.weighted_jet_projection_fiber_stable fun m => jets_invariant_of_idempotent X
        (by rw [C.P_mul_P, Set.inter_self])
      (fun q => invariant_iff_map_le.2 (hXe _ (C.eval_pairing_cancels m) q)) _ _
  have core := C.dist_successive_splits_le (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) hScaledFloor
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + cappedFractFloor (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.digit_order_refines_off_boundary hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.digit_order_refines_off_boundary hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (primePowerCell p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(hZeroCase n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← ProjectionDecomposition.generated_eval_zero_eq_jet_splits p hx f i₀ hX (fun k =>
      digit_nonneg_and_lt (pos _) le_rfl _) hRepresents,
    ← ProjectionDecomposition.generated_eval_zero_eq_jet_splits p hx f i' hX (fun k => digit_nonneg_and_lt (pos _) le_rfl _) hRepresentsI,
    ← ProjectionDecomposition.generated_eval_zero_eq_jet_splits p hx f i hX (fun k => digit_nonneg_and_lt (pos _)
        (hτ _).1 _) hDigitSpec, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [hRepresentsI.cellClosure, gradedIntersectionValSum, gradedIntersectionValSum]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (ValuedLattice.valDist_triangle _ _ _).trans ((add_le_add core ((C.dist_graphSubgroup_le _ _ _).trans hApproxGen)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem eventually_dist_generated_split_le (ϱ f : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : LocalModels.CellDecomposition M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleModel.endomorphismAlgebra, (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd u ≤ S) →
          ∀ q, (X.b q).mapEnd u ≤ X.b q) →
      Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' → GluedAlongPieces e c (fun m =>
          primePowerCell p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        ValuedLattice.dist2 (ApproximableFamily.gradedJetMap j' (0 : K) (primePowerCell p h j' 0 ϱ)
            (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))
          ((primePowerCell p h j' 0 ϱ).cellClosure Unit (ApproximableFamily.gradedJetMap j (0 :
              K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (gradedIntersectionValSum h ϱ f (ApproximableFamily.gen
      (FrobeniusData.iterateFrobenius2 K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => intersection_val_sum_le_card_mul_mass _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, gradedIntersectionValSum h ϱ f (ApproximableFamily.gen
      (FrobeniusData.iterateFrobenius2 K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := exists_range_eq_approxClosure α α' ϱ (shifted_grid_inter_Icc_finite (prime_pow_real_pos p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := eventually_two_div_prime_pow_le p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) (τ m)) ∩
      Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => shifted_grid_inter_Icc_finite (prime_pow_real_pos p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := exists_range_eq_approxClosure α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := eventually_two_div_prime_pow_le p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := local_model_log_estimate p h ϱ e h₁ h₂ (Γ := exists_bounded_coeffs_det_ne_zero (p ^ (f +
      i')) 0 ∪ (exists_bounded_coeffs_det_ne_zero (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (shifted_grid_inter_Icc_finite (prime_pow_real_pos p _) _ _ _).union ((shifted_grid_inter_Icc_finite
          (prime_pow_real_pos p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := exists_bounded_coeffs_det_ne_zero (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := exists_bounded_coeffs_det_ne_zero (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R,
        exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := exists_bounded_coeffs_det_ne_zero (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := exists_bounded_coeffs_det_ne_zero (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R,
        exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) (τ m)))
  refine (dist_split_le_intersection_sum_error h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) (τ m)) (abs_le.1 (C.m_bound k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
