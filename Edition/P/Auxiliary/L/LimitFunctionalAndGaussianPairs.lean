/- Reading edition
Constructs limiting functionals from rescaled filtrations along an ultrafilter, identifies
joint distributions of pairs as Gaussian, and combines these to verify the admissibility
axioms, distance preservation and additivity under box sums.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
import P.Auxiliary.L.LimitsOfTransformedHeights
import P.Auxiliary.L.LimitJointMeasureProperties
import P.Auxiliary.L.LatticeExpressionClosure
import P.Auxiliary.G.GaussianPairQuadrantMeasures

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

private theorem dist_box_two_smul {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, MetricCone.dist_smul_smul, dist_comm, mid, dist_left_geodesic x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace LimitConstruction
variable (P : LimitConstruction) (W : ℕ → SystemTransform) (𝒰 : Ultrafilter ℕ)
theorem exists_limit_functionals : ∃ J Δ, P.SchemeValuesConverge W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => exists_ultrafilter_limit 𝒰 fun i => P.Δ ℓ (s.mapPaths (W i).weightedCopies), fun s hs =>
    ⟨(P.transformLimit_ultralimit P.model.nestedBound_self 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.transformLimit_ultralimit (P.model.nestedBound_at_prime hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem jointMeasure_rescale (W : SystemTransform) {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    Filtration2.jointMeasure (P.F (W.weightedCopies x)) (P.F (W.weightedCopies x')) = W.extendedGroupLaw (Filtration2.jointMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weightedCopies_eq_sum, W.weightedCopies_eq_sum, SystemTransform.extendedGroupLaw]
  exact P.jointMeasure_sum_right (I := I ∪ I') (hI.mono2 Finset.subset_union_left) (hI'.mono2 Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem exists_gaussian_limit_joint (hW : SystemTransform.VanishingWeights W) {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂Filtration2.jointMeasure (P.F ((W i).weightedCopies x)) (P.F ((W i).weightedCopies x'))) atTop
          (𝓝 (∫ z, f z ∂gaussianPair p q r)) := by
  have h2 : MemLp id 2 (Filtration2.jointMeasure (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨Filtration2.memLp_fst_jointMeasure _ _, Filtration2.memLp_snd_jointMeasure _ _⟩
  have h0 : ∫ z, z ∂Filtration2.jointMeasure (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.state_comparison_of_same_subset finite_support_chain_closure P.model hx).1]
    nth_rw 2 [(P.rep.state_comparison_of_same_subset finite_support_chain_closure P.model hx).1]
    rw [← (P.rep.state_comparison_of_same_subset finite_support_chain_closure P.model hx').1, Filtration2.degree_eq_integral_fst _ (P.F x'), Filtration2.degree_eq_integral_snd (P.F x),
      ← integral_pair (Filtration2.integrable_fst _ _) (Filtration2.integrable_snd _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.weighted_planar_central_limit _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (Filtration2.memLp_fst_jointMeasure (P.F x) (P.F x')).integrable_sq
    have sq₂ := (Filtration2.memLp_snd_jointMeasure (P.F x) (P.F x')).integrable_sq
    have hTwiceFiltration := (Filtration2.integrable_fst_mul_snd (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub hTwiceFiltration
    rw [Filtration2.dist_sq_eq_integral_shiftOverlap]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ hTwiceFiltration, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.jointMeasure_rescale _ hx hx', integral_gaussianPair p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hl : P.SchemeValuesConverge W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : SystemTransform.VanishingWeights W)
include hl h𝒰 hW

private theorem SchemeValuesConverge.pair2 {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (ϑ : ℝ) :
    J (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.exists_gaussian_limit_joint hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have hShiftedLimit := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [integral_hinge_gaussianPair hd] at hShiftedLimit
  have valid : (Scheme2.pair2 x x' ϑ).IsStandard PartitionPath.IsAdapted2 :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) hShiftedLimit
  rw [(W i).map_towerEval]
  exact P.rep.tower_value_eq_hinge finite_support_chain_closure P.model ((W i).map_preserves_admissibility hx) ((W i).map_preserves_admissibility hx') ϑ

theorem SchemeValuesConverge.isModelIff : importedIsModel PartitionPath.IsAdapted2 J Δ :=
  have lim : TransformLimit 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { additionLawsExistIff := lim.additionLawsExistIff P.model.additionLawsExistIff
    transfer_prime_family_laws := lim.transfer_prime_family_laws P.model.transfer_prime_family_laws fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).map_system_admissible hs) ((W i).map_system_admissible hs')
    scale := fun s _ hξ hs => lim.scale_transfer_props P.model s hξ hs
    convex := fun s hs => lim.convexOn_weights P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.dist_eq_quantileDist finite_support_chain_closure P.model hx hx' hc]
      exact hl.pair2 h𝒰 hW hx hx' ϑ }
variable {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsAdapted2 J M F)
include r

private theorem SchemeValuesConverge.tendsto_dim_of_limit {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x : PartitionPath CoordSlot // x.IsAdapted2} × ℝ) ι) :
    Tendsto (fun i => FiniteRankModel.size2 (M := P.M) (w.eval (stepAt PartitionPath.IsAdapted2 fun x => P.F ((W i).weightedCopies x)))) 𝒰
      (𝓝 (FiniteRankModel.size2 (M := M) (w.eval (stepAt PartitionPath.IsAdapted2 F)))) := by
  refine r.tendsto_dim_of_limit finite_support_chain_closure (hl.isModelIff h𝒰 hW) _ PartitionPath.IsAdapted2 (fun _ h => h) finite_support_chain_closure.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).weighted_copies_zero, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).map_system_admissible hs), integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  rfl

private theorem SchemeValuesConverge.exists_gaussian_joint {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ Filtration2.jointMeasure (F x) (F x') = gaussianPair p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.exists_gaussian_limit_joint hW hx hx'
  refine ⟨p, q, s, hd, eq_of_quadrant_and_weak_limit (l := 𝒰)
    (fun i => Filtration2.jointMeasure (P.F ((W i).weightedCopies x)) (P.F ((W i).weightedCopies x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [Filtration2.jointMeasure_Ici_prod_Ici]
    have word := hl.tendsto_dim_of_limit h𝒰 hW r ((LatticeExpr.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [LatticeExpr.eval, stepAt] at word
    exact word
  · have hLinearGrowth : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf hLinearGrowth).mono_left h𝒰

theorem SchemeValuesConverge.dist_eq2 {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.exists_gaussian_joint h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, Filtration2.dist_sq_eq_integral_shiftOverlap, law, integral_sq_sub_gaussianPair]
theorem SchemeValuesConverge.exists_gaussian_dim (x x' : PartitionPath CoordSlot) (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) : ∃ p q r, ∀ a b,
    FiniteRankModel.size2 (M := M) ((F x).step a ⊓ (F x').step b) = gaussianQuadrant p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.exists_gaussian_joint h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← gaussianPair_quadrant, ← law, Filtration2.jointMeasure_Ici_prod_Ici]; rfl⟩
theorem SchemeValuesConverge.abelianProd : DisjointDimensionProduct PartitionPath.IsAdapted2 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_expr_of_generated hS
  obtain ⟨w', rfl, hRow⟩ := exists_expr_of_generated hT
  obtain ⟨v, hVectorTimesRow⟩ := w.exists_vectorTimesRow w'
  have step : ∀ i {A : Finset CoordSlot} (x : PartitionPath CoordSlot) (a : ℝ), x.IsAdapted2 → x.Adapted2 A →
      (P.F ((W i).weightedCopies x)).step a ∈ supportedSteps PartitionPath.IsAdapted2 P.F ((W i).copySupport A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).map_preserves_admissibility hx, (W i).supported_weighted_copies hA, rfl⟩
  have lim := hl.tendsto_dim_of_limit h𝒰 hW r v
  rw [hVectorTimesRow M.toSubmoduleModel] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendsto_dim_of_limit h𝒰 hW r w).mul (hl.tendsto_dim_of_limit h𝒰 hW r w'))
  rw [hVectorTimesRow P.M.toSubmoduleModel]
  exact P.prod _ _ ((W i).disjoint_copy_support hd) _ _ (on _ _ _ (step i)) (hRow _ _ _ (step i))

private theorem SchemeValuesConverge.box_of_box {y x x' : PartitionPath CoordSlot} (hy : y.IsAdapted2) (hx : x.IsAdapted2) (hx' : x'.IsAdapted2)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : PartitionPath CoordSlot}, z.IsAdapted2 → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.scale_eq_smul finite_support_chain_closure (hl.isModelIff h𝒰 hW) hz two_ne_zero,
        ← P.rep.scale_eq_smul finite_support_chain_closure P.model hz two_ne_zero]
      exact hl.dist_eq2 h𝒰 hW r hy (finite_support_chain_closure.scale hz (by norm_num))
  refine eq_box_of_dist_double ?_ ?_
  · rw [double hx, h, dist_box_two_smul, hl.dist_eq2 h𝒰 hW r hx hx']
  · rw [double hx', h, box_comm, dist_box_two_smul, hl.dist_eq2 h𝒰 hW r hx hx', dist_comm]

theorem SchemeValuesConverge.add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.Adapted2 I) (hx' : x'.Adapted2 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.box_of_box h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem SchemeValuesConverge.lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (hx : x.Adapted2 I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.lift_zero, MetricCone.zero_smul2, zero_box]
  have top : (PartitionPath.F (agreeOn I)).IsAdapted2 := ⟨I, PartitionPath.supported_F le_rfl⟩
  rw [← r.scale_eq_smul finite_support_chain_closure (hl.isModelIff h𝒰 hW) top ne]
  refine hl.box_of_box h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (finite_support_chain_closure.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.scale_eq_smul finite_support_chain_closure P.model top ne, P.lift ϱ I x hx]
theorem SchemeValuesConverge.dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.dist_eq2 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.dist_lift ϱ I x x' hx hx').trans (hl.dist_eq2 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end LimitConstruction

end AuxiliaryTheory
