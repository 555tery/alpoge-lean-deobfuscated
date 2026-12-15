/- Reading edition
Shows the group action preserves Gram pairings, has a compatible closed graph, permutes
basis elements and fixes functional elements, and derives nonnegativity of several Gram
pairings under support or vanishing hypotheses.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCancellationAndSplitting
import P.PrimeCoordinates.A.AdaptedLiftSumGramComputations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace SignedCoordinate
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ] (a : GroupAction2 Γ M) (g : Γ)

theorem gram_toFiltration (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y

theorem graph_isCompatibleCone : IsPairedFibreCone {x : M.F × M.F | a.toFiltration3 g x.1 = x.2} where
  zero := isoTransfer_zero _ _
  smul := by
    rintro c x _ (rfl : a.toFiltration3 g x = _)
    exact isoTransfer_smul _ _ c x
  box := by
    rintro x _ y _ (rfl : a.toFiltration3 g x = _) (rfl : a.toFiltration3 g y = _)
    exact isoTransfer_add _ _ x y
  closed := isClosed_eq ((isometry_mapFiltration (a.hom g) (a.size2 g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((supportFiberLimit_map p _ _ _ (a.hom g) (a.size2 g Unit)).symm.trans (supportFiberLimit_congr p _ _ _ _ fun v hMem => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hMem
    rw [Function.leftInverse_invFun (embed2 p).injective v]
    exact hz v hv'

end SignedCoordinate

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G) (h : Orthogonal2 p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
open SignedCoordinate
include h hG

theorem toFiltration_F (g : LinearGroup p j) {c : finitaryGL p} (hc : ∀ a, c.1 (reduceCoeffs a) =
    reduceCoeffs (g.1 a)) {d : CoordSpace p} (hd : d ≠ 0) :
    O.T.b.toFiltration3 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, subspaceLiftSum G (Submodule.span (ZMod p) {c.1 d}) n =
      (evenCoordinateAction W j).toFiltration3 g (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_span_le_prefix d] with n hn hB
    rw [even_coordinate_action_apply, rho_smul_submoduleValue h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.line_eq_low d hd, O.line_eq_low _ (by simpa using hd), O.T.hLowerMap g _ (isAdmissibleExtension_span h hG d),
      O.T.low_congr (isAdmissibleExtension_span h hG _) e]

theorem toFiltration_H_fixed {g : LinearGroup p j} {i : ℕ} (hg : finitaryLinearGroup.Support2 g i) {φ :
    CoordDual p} (hφ : IsAdmissibleForm p φ) (hi : vanishesBelow p i φ) :
    O.T.b.toFiltration3 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := functionalElement_supported_disjoint h hG hφ hi
  rw [O.functional_eq φ hφ, O.T.transfer_equivariant, even_coordinate_action_apply,
      on _ _ (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg) hI.symm]

theorem gram_lowElement_F_nonneg (g : LinearGroup p j) (i : ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.lowerSumExcept g i) (O.Z.F 1 d) := by
  have hG' := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have hScaleEq := norm_up_sq h hG (reduce_basis_image_ne_zero g i)
  have hNormSq5 : norm2 (O.lowerSumExcept g i) ^ 2 = j * dyadicScale η := by rw [(norm_inner_dist_of_box_eq_zero
      (O.opposite_growth_lower_sum_except h hG g i)).1, O.norm_graph_map, hScaleEq]
  have hLogEq := O.sq_norm_F_one_eq_log h hG hd
  have pos : 0 ≤ Real.log p + j * dyadicScale η := by rw [← hNormSq5, ← hLogEq]; positivity
  have le : dist (O.lowerSumExcept g i) (O.Z.F 1 d) ≤ √(Real.log p + j * dyadicScale η) := by
    rw [O.line_eq_low d hd]
    refine O.T.dist_low_le_of_eventually_le (admissibleExtension_growthSum_erase h hG g i) (isAdmissibleExtension_span h hG d) ?_
    filter_upwards [hasOppositePairs_eventually_split h hG g i, eventually_span_le_prefix d,
        finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := gram_hasOppositePairs_self h hG n
    rw [inner_self, hV, normOf_box_sq, hScaleEq, gram_eq_zero_of_on_adapted hG'.1 (adapted_of_fixed_coord hG'.2)
        (isAdapted_erase_sum h hG g i _)] at e₁
    have e₂ := sum_inner_le_inner_finset_box_sum (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (evenLinearForm (survives g k))
    rw [Finset.sum_congr rfl fun k hk => gram_submoduleValue_up h hG hB (reduce_basis_image_ne_zero g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), inner_comm] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_norm_sq_sub_inner, norm_sq_spanLiftSum h hG hd hB, transformedGrowthSum]
    rw [transformedGrowthSum] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [dist_sq_eq_norm_sq_sub_inner, hNormSq5, hLogEq] at this
  linarith

include hγ
theorem act_filtration_step (g : LinearGroup p j) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    O.T.b.toFiltration3 g (O.Z.F γ (reduceCoeffs a)) = O.Z.F γ (reduceCoeffs (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_finitary_gl_reduce_coeffs g
  obtain ⟨i, hi⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  rw [← hc]
  refine (O.Z.pair_cone_extend O.Z (graph_isCompatibleCone O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.toFiltration_F h hG g hc (ne_zero_of_not_supported_in_prefix hd)
  · rw [dual_fixed_by_reduced_action hi hc hφ']
    exact O.toFiltration_H_fixed h hG hi hφ hφ'

theorem gram_F_graph_nonneg_of_supported {i : ℕ} {u : W.M.F} (hu : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding i) u)
    (hz : ∀ d, ¬ supportBelow p i d → ∀ᶠ n in atTop, pairing2 (truncatedSum G n) u ≤ pairing2 (subspaceLiftSum G
        (Submodule.span (ZMod p) {d}) n) u)
    {d : CoordSpace p} (hd : d ≠ 0) : 0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  rw [inner_comm]
  refine (O.Z.cone2 (isFibreClosedCone_gram_nonneg O.T.mass (O.inducedMap u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.gram_graph_F_nonneg_of_eventually h hG (ne_zero_of_not_supported_in_prefix hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := functionalElement_supported_disjoint h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.functional_eq φ hφ, inner_comm]
    exact (gram_eq_zero_of_disjoint_support hI.symm (liftFunctional_polar_supported h hG hφ).1 on hu).ge.trans
        (O.gram_le_gram_graph_map _ _)

theorem scaled_adjoint_product_nonneg {i : ℕ} {u : W.M.F} (hu : Invariant2 (restrictTo (initialCoordSet (p ^ (j +
    1)) evenEmbedding i)) u) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  refine O.gram_F_graph_nonneg_of_supported h hG hγ (hu.supported_on_of_depends_on (restrict_dependsOn _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := reduce_coeffs_surjective2 (j := j) d
  obtain ⟨g, rfl, hg⟩ := exists_basis_image_fixing_prefix hd
  exact (gram_spanLiftSum_eventually_eq h hG (isAdapted_of_fixed_initial hg hu)).mono fun _ hn => hn.1.ge

theorem gram_F_graph_nonneg_of_vanishing {g : LinearGroup p j} {i : ℕ} {u : W.M.F} (hu : (coordinateExpansion evenEmbedding g i).On2 u)
    (hz : ∀ᶠ n in atTop, ∀ ExpansionTermIndex ≤ firstCoordsSubmodule p n,
        pairing2 (subspaceLiftSum G ExpansionTermIndex n) u = 0) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  obtain ⟨n, hn, hi⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  refine O.gram_F_graph_nonneg_of_supported h hG hγ (supportedOn_initial_of_adapted hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, eventually_span_le_prefix d] with m hm hB
  rw [← submoduleValue_bot h hG, hm _ hB, hm _ bot_le]

theorem lowElement_cancels_and_orthogonal (g : LinearGroup p j) (i : ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    Filtration2.CancelsOnSteps (O.G' (survives g i)) (O.lowerSumExcept g i) (O.Z.F γ d) ∧
        pairing2 (O.lowerSumExcept g i) (O.Z.F γ d) = 0 := by
  obtain ⟨hMain, off⟩ := O.adapted_growth_cancellation_and_gram h hG g i
  obtain ⟨n, hn, hi⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ pairing2 (O.lowerSumExcept g i) (O.Z.F γ d) := by
    refine (O.Z.cone2 (isFibreClosedCone_gram_nonneg O.T.mass (O.lowerSumExcept g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.gram_lowElement_F_nonneg h hG g i (ne_zero_of_not_supported_in_prefix hd)
    · obtain ⟨I, hI, on⟩ := functionalElement_supported_disjoint h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (isAdapted_of_disjoint_support hn hi hI on)
      rw [hMain.compatible_iff_inner_add_eq_zero, inner_comm, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.functional_eq φ hφ, inner_comm]
      exact k.ge
  have h₂ := ((O.cancelled_growth_of_reduce_ne_zero h hG (reduce_basis_image_ne_zero g i)).weight3 hγ).1 d hd
  have h₃ := hMain.inner_add_inner_nonpos (O.Z.F γ d)
  rw [hMain.compatible_iff_inner_add_eq_zero]
  rw [inner_comm] at h₁ h₂
  rw [inner_comm (O.lowerSumExcept g i)]
  constructor <;> linarith
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
