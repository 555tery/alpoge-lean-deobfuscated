/- Reading edition
Establishes breakpoint minimality, scaling compatibility, vanishing radius bounds, and
eventual pair bounds for partition path approximations, and obtains a limiting rank with
exponential scaling.
-/

module

public import P.Auxiliary.C.ConfigurationAttachmentRefinements
public import P.Auxiliary.P.PairingProductsAndRowComparison
public import P.Auxiliary.B.BalancedWordSplittingAndCounting
public import P.Auxiliary.P.PartitionPathGaussianFiltrations
import P.Auxiliary.U.UltrafilterLimitRankRealization

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {I I' : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem breakpoints_valid_of_adapted (hx : x.IsAdapted2) : IsBreakpointSet x (minimalBreakpoints x) :=
    Transfer2.breakpoints_valid_of_adapted hx
theorem breakpoints_subset {E : Finset ℝ} (h : IsBreakpointSet x E) : minimalBreakpoints x ⊆ E := Transfer2.breakpoints_subset h
theorem top_path_approximation_trivial : (canonicalConfig I j PartitionPath.topPath).IsBasis2 := Transfer2.top_path_approximation_trivial
theorem approx_scaled_path_eqv (hx : x.IsAdapted2) {y : ℝ} (hy : 0 ≤ y) : (canonicalConfig I j (shift3 x y)).Eqv
    ((canonicalConfig I j x).scale_transfer_props y) :=
  Transfer2.approx_scaled_path_eqv hx hy
theorem approx_dual_eqv : (canonicalConfig I j x).reflect2.Eqv (canonicalConfig I j x) := Transfer2.approx_dual_eqv
theorem tendsto_radius_bound_zero (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Tendsto (fun j =>
    (canonicalConfig I j x).radius2) atTop (𝓝 0) :=
  Transfer2.tendsto_radius_bound_zero I x
theorem eventually_pair_ex_bounded (F : Flat) {x y : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (hy :
    IsAdmissible I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (pair2 s (canonicalConfig I j y) (canonicalConfig I j x)).ex F s ≤ B :=
        Transfer2.eventually_pair_ex_bounded F hx hy hs

theorem eventual_disjoint_path_estimate (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι →
        Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsAdmissible I (b k).c.1 ∧ IsAdmissible I' (b k).c.2) (ha : ∀ i, IsAdmissible I (a i).c.1 ∧
        IsAdmissible I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (matrixPair 1 (fun k => (canonicalConfig (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonicalConfig (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (matrixPair 1 (fun k => ((canonicalConfig I j (b k).c.1).mul (canonicalConfig I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonicalConfig I j (a i).c.1).mul (canonicalConfig I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := Transfer2.eventual_disjoint_path_estimate F hd b a m hb ha hη

theorem exists_eigen_rank_limit (F : Flat) : ∃ r, IsLimitRelation F r ∧ r.IsEigen := Transfer2.exists_eigen_rank_limit F

theorem IsLimitRelation.reflect2 {F F' : Flat} (hm : IsVerticalReflection F F') {r} (h : IsLimitRelation F r) :
    IsLimitRelation F' r.reflect2 :=
  Transfer2.dual_limit_relation_of_reflection hm h

end AuxiliaryTheory.PlanarValuation
