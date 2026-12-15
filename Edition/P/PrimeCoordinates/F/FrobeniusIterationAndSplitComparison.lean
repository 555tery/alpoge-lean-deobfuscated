/- Reading edition
Bounds distances between successive coordinate splits and identifies graded evaluations of
generated families at zero with iterated Frobenius pullbacks and weighted jet splits.
-/

module

public import P.PrimeCoordinates.W.WeightedJetProjectionAndFrobeniusPullback
public import P.Auxiliary.P.ProjectiveFiltrationGradedJets

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

theorem ProjectionDecomposition.dist_successive_splits_le (F : ProjectionDecomposition M I) {x h w₀ w w' c' : I →
    ℤ} {Y : M.Sub Unit} (hY : F.IsFiberStable h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    ValuedLattice.dist2 (F.inducedMap (-x) (F.inducedMap w' Y)) (F.inducedMap c' (F.inducedMap (-x)
        (F.inducedMap w Y))) ≤ 4 * val (F.E B) +
      2 * (intersectionValSum (fun n => F.E {k | n ≤ (-x) k}) s (F.inducedMap (-x) (F.inducedMap w' Y)) -
        intersectionValSum (fun n => F.E {k | n ≤ (-x) k}) s (F.inducedMap (-x) (F.inducedMap w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have hSplitDistLe := ProjectionDecomposition.dist_split_split_le_of_refinement_off hY H
  have hBaseSplitDistLe := ProjectionDecomposition.dist_split_split_le_of_refinement_off hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.dist_graphSubgroup_le (-x) _ _).trans hSplitDistLe
  have h₂ := F.dist_commuted_splits_le (-x) w' (F.inducedMap w Y) s hs
  have h₃ := (intersection_val_sum_sub_le_card_dist (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans
      (mul_le_mul_of_nonneg_left hSplitDistLe card)
  have h₄ := (intersection_val_sum_sub_le_card_dist (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans
      (mul_le_mul_of_nonneg_left hBaseSplitDistLe card)
  have h₅ := F.intersection_val_sum_le_split w (F.inducedMap w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [ProjectionDecomposition.split_eq_of_fiber_order_iff (F.fiber_stable_split_neg x _) hc',
      F.intersection_val_sum_split_eq, F.intersection_val_sum_split_eq]
  rw [ValuedLattice.valDist_comm] at h₁
  linarith [ValuedLattice.valDist_triangle (F.inducedMap (-x) (F.inducedMap w' Y)) (F.inducedMap (-x)
      (F.inducedMap w' (F.inducedMap w Y)))
    (F.inducedMap w' (F.inducedMap (-x) (F.inducedMap w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def frobeniusPowerData (i : ℕ) : FrobeniusData K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem frobenius_power_up_root_add (f i : ℕ) (s : OnePoint K) :
    (frobeniusPowerData K p i).up 1 ((FrobeniusData.iterateFrobenius2 K p).exists_root_of_pow_eq (f + i) s) =
        (FrobeniusData.iterateFrobenius2 K p).exists_root_of_pow_eq f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem frobenius_root_zero (f : ℕ) : (FrobeniusData.iterateFrobenius2 K p).exists_root_of_pow_eq f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem frobenius_power_up_zero (i : ℕ) : (frobeniusPowerData K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem generated_eval_zero_eq_pull_jets (f i : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) (c :
    LocalModels.CellDecomposition M) :
    ApproximableFamily.gradedJetMap (f + i) (0 : K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) =
        (X.pull (frobeniusPowerData K p i)).gradedJetSpace (chartMatrix (0 : K)) c := by
  have det : (chartMatrix ((0 : K) : OnePoint K)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hX' : (X.pull (frobeniusPowerData K p i)).HasFiniteDegree := (X.pull_growth_and_degree _).2.1.2 hX
  have e : ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX = ApproximableFamily.gen
      (FrobeniusData.iterateFrobenius2 K p) (f + i + 0) _ hX' := ApproximableFamily.ext fun s => by
    change X.eval2 _ = (X.pull (frobeniusPowerData K p i)).eval2 _
    rw [SaturatedFamily.generic_fiber_pull _ _ _ (pointToModel_ne_zero _), ← FrobeniusData.pointToModel_up_one,
        add_zero, frobenius_power_up_root_add]
  rw [e, ApproximableFamily.gradedJetMap_gen, frobenius_root_zero]
  exact SaturatedFamily.gradedJetSpace_translate det _ c det (one_smul K _).symm _ 0 (by simp [CellDecomposition.smul])
      (by simp [CellDecomposition.smul])
theorem ProjectionDecomposition.generated_eval_zero_eq_jet_splits {F : ProjectionDecomposition M I} {x w : I →
    ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : SaturatedFamily M}
    (hX : X.HasFiniteDegree) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : LocalModels.CellDecomposition M}
    (hc : F.DegreeCompatible c fun k => (p ^ i : ℕ) * x k + w k) : ApproximableFamily.gradedJetMap (f + i) (0 :
        K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) =
      F.inducedMap (-x) (F.inducedMap w (F.weightedJetProjection x R (X.jets (chartMatrix (0 : K)) _))) := by
  rw [generated_eval_zero_eq_pull_jets, ProjectionDecomposition.gradedJetSpace_pull hx X (frobeniusPowerData K p i) _ hw hc,
      frobenius_power_up_zero]
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
