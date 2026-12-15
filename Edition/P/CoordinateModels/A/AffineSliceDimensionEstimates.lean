/- Reading edition
Relates the truncated index count to weighted simplex points and bounds the dimension
error of affine slices in general position using lift and codimension estimates.
-/

module

public import P.CoordinateModels.W.WeightedWittBlocksAndLeadingTerms
import P.CoordinateModels.D.DimensionGainFromMonomialShifts

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ)
theorem slice_inf (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.CoordPolynomial S.P ≤ Z') :
    S.blockRelationSpace t (Z ⊓ Z') = S.blockRelationSpace t Z ⊓ S.blockRelationSpace t Z' := by
  rw [blockRelationSpace, S.m.lift_inf Z Z' (S.baseKernel_le_exceptional.trans h), (LatticePointCounting.matrix_map_comap_gc S.monomialActionMatrix).u_inf, inf_inf_distrib_left]
  rfl
theorem card_layeredIndex_eq_ncard_points : (Fintype.card (LayeredIndex S.p dep S.P.N) : ℝ) =
    (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => LatticePointCounting.mem_period_points_zero_iff.symm))

private theorem GoodDegreeBlock.constant_nonneg {S : AffineWeightedSystem dep} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ} (h : S.GoodDegreeBlock t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem dim_lift_bounds {Z : S.Ω.Sub Unit} (h : S.X.CoordPolynomial S.P ≤ Z) :
    size2 (Z ⊓ S.X.M S.P) - size2 (S.X.baseKernel S.P) ≤ size2 (S.m.lift Z) ∧
      size2 (S.m.lift Z) ≤ size2 (Z ⊓ S.X.M S.P) - size2 (S.X.baseKernel S.P) + 2 * S.P.ε * S.X.relativeMass S.P := by
  have lower := S.m.lowerBound5 Z
  have upper := S.m.upperBound5 Z
  rw [inf_eq_right.2 (S.baseKernel_le_exceptional.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) ≤ S.P.ε * (2 * S.X.relativeMass S.P) :=
    mul_le_mul (by nlinarith [LatticePointCounting.epsilon_le_one S]) S.box_mass_le_twice_relativeMass
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.eight_le_delta]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem relativeDimensionGain_eq_sub : S.X.relativeMass S.P = size2 (S.X.M S.P) - size2 (S.X.CoordPolynomial S.P) := by
  rw [GeometricPoint2.relativeMass, ValuedLattice.rel, inf_eq_right.2 S.exceptional_le_main]
  rfl
end AffineWeightedSystem

theorem total_layout_size_le (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GoodDegreeBlock t C₀ →
    |Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P| ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, count⟩ := LatticePointCounting.exists_lattice_count_two_sided dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittPolynomials.CoordIndex dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.constant_nonneg
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.relativeMass_simplex_error
  have hPolyBound2 := LatticePointCounting.base_volume_mass_le_two_rel S
  have hε := S.ok.ε_pos
  have hε₁ := LatticePointCounting.epsilon_le_one S
  have hr := S.ok.r_pos
  have hm : 0 ≤ size2 (S.leadingCoefficientSpace t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_layeredIndex_eq_ncard_points]
  set V := volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hENonneg : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.degreeScale * size2 (S.leadingCoefficientSpace t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.degreeScale * size2 (S.leadingCoefficientSpace t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.degreeScale * size2 (S.leadingCoefficientSpace t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * (S.P.ε * (2 * S.X.relativeMass S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPolyBound2 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have hLowMul := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem uniform_slice_sum_codim_bound (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GoodDegreeBlock t C₀ →
    size2 (⊤ : S.m.N.Sub Unit) - size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.CoordPolynomial S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, count⟩ := LatticePointCounting.exists_shrunk_lattice_count_lower dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.constant_nonneg
  have image := LatticePointCounting.lattice_count_dim_gap_add_le S t ht.high
  have top := (S.dim_lift_bounds (le_top (a := S.X.CoordPolynomial S.P))).2
  have hLiftTop := (S.dim_lift_bounds le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.exceptional_le_main] at hLiftTop
  have l₂ := (abs_le.1 S.relativeMass_simplex_error).2
  have hPolyBound2 := LatticePointCounting.base_volume_mass_le_two_rel S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hDimDiffNonneg : 0 ≤ size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel) := sub_nonneg.2 (dim_strictMono.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.degreeScale * (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hDimDiffNonneg
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * (S.P.ε * (2 * S.X.relativeMass S.P)) := by gcongr
  linarith [S.relativeDimensionGain_eq_sub]

theorem uniform_slice_dim_error (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ Z, S.X.CoordPolynomial S.P ≤ Z → Z ≤ S.X.M S.P →
    |size2 (S.blockRelationSpace t Z) - (size2 Z - size2 (S.X.CoordPolynomial S.P))| ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := total_layout_size_le dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, hBoundSpec⟩ := uniform_slice_sum_codim_bound dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have hBoundAt := hBoundSpec S (hS.trans (min_le_right ..)) t ht
  have hRelation := LatticePointCounting.dim_sup_map_sub_eq S.monomialActionMatrix ((S.leadingCoefficientSpace t).pow _) (S.m.lift Z)
  have below := dim_strictMono.monotone (sup_le_sup_left (S.m.mono hO) (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix))
  have above := dim_strictMono.monotone (le_top (a := ((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift Z))
  obtain ⟨u₁, hu1⟩ := S.dim_lift_bounds (le_top (a := S.X.CoordPolynomial S.P))
  obtain ⟨z₁, z₂⟩ := S.dim_lift_bounds hO
  rw [S.m.lift_top, top_inf_eq] at u₁ hu1
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [dim_pow] at hRelation
  have pos : 0 ≤ C₂ * S.P.ε * S.X.relativeMass S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.relativeMass_pos.le
  rw [AffineWeightedSystem.blockRelationSpace, abs_le]
  constructor <;> linarith [S.relativeDimensionGain_eq_sub]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
