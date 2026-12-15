/- Reading edition
Constructs a projective filtration by normalized Frobenius limits, identifies its generic
fibers, and bounds its behavior under dimension-preserving maps using Gram estimates.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationScoreStability
public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity
import P.PrimeCoordinates.P.ProjectiveFiltrationApproximationLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev FrobeniusProjectiveFiltration (M : FiniteRankModel.{0} K) := ProjectiveFiltration (FrobeniusData.iterateFrobenius2 K p) M
def projectiveLimit (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) : FrobeniusProjectiveFiltration p M :=
  haveI : Nonempty (FrobeniusProjectiveFiltration p M) := ⟨0⟩
  limUnder atTop fun f => ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) N z f).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M)
omit [Infinite K] in
private theorem tendsto_rescaled_truncation (v : OnePoint K) : Tendsto (ProjectiveFiltrationLimits.component2 (FrobeniusData.iterateFrobenius2 K p) · (z v)) atTop (𝓝 (z v)) :=
  ProjectiveFiltrationLimits.tendsto_rescaled_truncation _ (Fact.out : p.Prime).one_lt _
theorem tendsto_projective_limit : Tendsto (fun f => ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ •
    (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) N z f).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f) atTop (𝓝 (projectiveLimit p N z)) :=
  haveI := Filtration2.importedComplete (L := ApproximableFamily (FrobeniusData.iterateFrobenius2 K p) M)
  haveI : Nonempty (FrobeniusProjectiveFiltration p M) := ⟨0⟩
  (LocalModels.ProjectiveFiltrationLimits.cauchySeq_of_pointwise_tendsto (ProjectiveFiltrationLimits.rescaled_generated_satisfies_condition _ N z) fun v _ => tendsto_rescaled_truncation p z v).tendsto_limUnder
theorem generic_fiber_projective_limit (s : OnePoint K) : (projectiveLimit p N z).eval2 s = supportFiberLimit p N z s := by
  have hFamilyFiltration := Filtration2.lipschitz_map (ApproximableFamily.ev (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M) s) (ApproximableFamily.val_apply2 s) (ApproximableFamily.top_apply2 s)
  exact tendsto_nhds_unique (((hFamilyFiltration.continuous.tendsto _).comp (tendsto_projective_limit p N z)).congr fun f =>
    ProjectiveFiltrationLimits.generic_fiber_rescaled_generated _ N z f s) (tendsto_supportFiberLimit p N z s)
theorem projective_limit_condition : ProjectiveFiltration.IsSupportingFiltration N z (projectiveLimit p N z) :=
  LocalModels.ProjectiveFiltrationLimits.filtration_condition_of_tendsto (ProjectiveFiltrationLimits.rescaled_generated_satisfies_condition _ N z) (fun v _ => tendsto_rescaled_truncation p z v) (tendsto_projective_limit p N z)
theorem norm_projective_limit_eq_fiber (s : OnePoint K) : norm2 (projectiveLimit p N z) = norm2 (supportFiberLimit p N z s) := by rw [← generic_fiber_projective_limit, ProjectiveFiltration.normFromZero_genericFiber]
theorem projective_limit_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    projectiveLimit p {a, b} z = ProjectiveFiltration.constantLift _ (z a ⊞₂ z b) :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by rw [generic_fiber_projective_limit, supportFiberLimit_pair p z s h, ProjectiveFiltration.genericFiber_constantLift]
theorem local_pairing_pair_sub_degree_le_gram {a b : OnePoint K} (h : a ≠ b) (x y : TriBits M) {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ - ξ.degree4 ≤ pairing2 ξ (ProjectiveFiltration.constantLift _ (x ⊞₂ y)) := by
  classical
  have := (projective_limit_condition p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [projective_limit_pair p _ h, ProjectiveFiltration.filtrationScore, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem projective_limit_map_filtration {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    projectiveLimit p N (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) = (projectiveLimit p N z).hom φ hφ :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by rw [generic_fiber_projective_limit, supportFiberLimit_map, ProjectiveFiltration.generic_fiber_hom, generic_fiber_projective_limit]
theorem projective_limit_add_cancelling_smul {n n' : TriBits M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    projectiveLimit p N (fun v => z v ⊞₂ a v • n) = projectiveLimit p N z ⊞₂ ProjectiveFiltration.constantLift _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', pairing2 (supportFiberLimit p N z s) m = pairing2 (supportFiberLimit p N z s') m := fun s s' => by
    have sum := norm_supportFiberLimit_indep p N (fun v => z v ⊞₂ a v • n) s s'
    rw [support_fiber_add_smul p N z s hn hk, support_fiber_add_smul p N z s' hn hk] at sum
    have := normOf_box_sq (supportFiberLimit p N z s) m
    rw [sum, normOf_box_sq, norm_supportFiberLimit_indep p N z s s'] at this
    linarith
  refine ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
  have hProConst := (projectiveLimit p N z).tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ m)
  simp only [generic_fiber_projective_limit, ProjectiveFiltration.genericFiber_constantLift, const _ s] at hProConst
  rw [ProjectiveFiltration.genericFiber_box_of_gram_le, generic_fiber_projective_limit, generic_fiber_projective_limit, ProjectiveFiltration.genericFiber_constantLift, support_fiber_add_smul p N z s hn hk]
  rw [generic_fiber_projective_limit, ProjectiveFiltration.genericFiber_constantLift]
  exact (tendsto_nhds_unique tendsto_const_nhds hProConst).le

theorem gram_div_le_local_pairing (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : FrobeniusProjectiveFiltration p M) : pairing2 (projectiveLimit p N z) η / ξ ≤ ProjectiveFiltration.localPairing s (ξ⁻¹ • supportFiberLimit p N z s) η :=
  ProjectiveFiltrationLimits.gram_div_le_local_pairing_limit _ N z (tendsto_projective_limit p N z) h2 hs (tendsto_supportFiberLimit p N z s) hξ h0 η
private theorem gram_div_card_sub_two_le_pairing (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : FrobeniusProjectiveFiltration p M) :
    pairing2 (projectiveLimit p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ ProjectiveFiltration.localPairing s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • supportFiberLimit p N z s) η :=
  gram_div_le_local_pairing p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem dist_pushforward_limit_sq_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') :
    dist ((projectiveLimit p N z).pushforward2 d) (projectiveLimit p N fun v => d.toFiltration3 (z v)) ^ 2 ≤
      norm2 (projectiveLimit p N fun v => d.toFiltration3 (z v)) ^ 2 - norm2 (projectiveLimit p N z) ^ 2 := by
  have H := projective_limit_condition p N z
  obtain ⟨fin, deg⟩ := ProjectiveFiltration.finiteDegree_pushforward_and_score_le N z d H.fin
  have twice_score_sub_norm_sq_le := (projective_limit_condition p N fun v => d.toFiltration3 (z v)).twice_score_sub_norm_sq_le fin
  rw [(ProjectiveFiltration.pushforward_gram_le_and_norm_eq _ (projectiveLimit p N z) d).2] at twice_score_sub_norm_sq_le
  linarith [H.eq]
private theorem le_gram_mapped_fiber_pushforward {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : norm2 (projectiveLimit p N z) ^ 2 - (N.card - 2) * (norm2 (projectiveLimit p N z) *
      (norm2 (projectiveLimit p N fun v => d.toFiltration3 (z v)) - norm2 (projectiveLimit p N z))) ≤
        pairing2 (d.toFiltration3 (supportFiberLimit p N z s)) (((projectiveLimit p N z).pushforward2 d).eval2 s) := by
  classical
  have H := projective_limit_condition p N z
  have hProEstimate := gram_div_card_sub_two_le_pairing p N z h3 hs (projectiveLimit p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := ProjectiveFiltration.finiteDegree_pushforward_and_score_le (insert s N) (Function.update z s (κ⁻¹ • supportFiberLimit p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • supportFiberLimit p N z s) v = z v := fun v hWitness =>
    Function.update_of_ne (ne_of_mem_of_not_mem hWitness hs) _ _
  rw [LocalModels.ProjectiveFiltrationLimits.filtrationScore_insert hs off, LocalModels.ProjectiveFiltrationLimits.filtrationScore_insert hs fun v hWitness => congrArg d.toFiltration3 (off v hWitness), Function.update_self,
    H.eq] at deg
  have le := ((projective_limit_condition p N fun v => d.toFiltration3 (z v)).le _ fin).trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm ..))
  have fib := ((projectiveLimit p N z).pushforward2 d).local_pairing_le_fiber_gram s (d.toFiltration3 (κ⁻¹ • supportFiberLimit p N z s))
  rw [(ProjectiveFiltration.pushforward_gram_le_and_norm_eq _ (projectiveLimit p N z) d).2] at le
  rw [d.transfer_smul, inner_smul_left2, NNReal.coe_inv, ← div_eq_inv_mul, ← d.transfer_smul] at fib
  rw [inner_self] at hProEstimate
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem mapped_fiber_comparison {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := norm2 (supportFiberLimit p N z s)
    let S' := norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s)
    dist (d.toFiltration3 (supportFiberLimit p N z s)) (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := le_gram_mapped_fiber_pushforward p N z d h3 hs
  have hDegreeEstimate := dist_pushforward_limit_sq_le p N z d
  rw [norm_projective_limit_eq_fiber p N z s, norm_projective_limit_eq_fiber p N _ s] at key hDegreeEstimate
  refine (dist_triangle _ (((projectiveLimit p N z).pushforward2 d).eval2 s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [dist_sq_eq_norm_sq_sub_inner, d.normOf_transfer, ProjectiveFiltration.normFromZero_genericFiber, (ProjectiveFiltration.pushforward_gram_le_and_norm_eq _ (projectiveLimit p N z) d).2, norm_projective_limit_eq_fiber p N z s]
    linarith
  · rw [← generic_fiber_projective_limit]
    exact (pow_le_pow_left₀ dist_nonneg (ProjectiveFiltration.dist_genericFiber_le ..) 2).trans hDegreeEstimate
theorem map_fiber_eq_of_norm_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s) ≤ norm2 (supportFiberLimit p N z s)) :
    d.toFiltration3 (supportFiberLimit p N z s) = supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s := by
  have h₁ := mapped_fiber_comparison p N z d h3 hs
  have h₂ := le_antisymm h (norm_support_fiber_le_of_map p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end AuxiliaryTheory.PrimeCoordinates
