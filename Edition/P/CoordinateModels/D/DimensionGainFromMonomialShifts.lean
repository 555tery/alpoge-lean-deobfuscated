/- Reading edition
Establishes Galois connections and dimension identities for matrix images of subspaces,
then shows that each low-weight monomial action adds the same dimension gap, so the
lattice count times the gap bounds a combined image dimension.
-/

module

public import P.CoordinateModels.L.LatticePointCountVolumeBounds

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
open FiniteRankModel SubmoduleModel

section StrictMeasuredSystem
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_map_comap_gc (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) :
    GaloisConnection (Sub.mapEndMatrix t : M.Sub ι → M.Sub κ) (Sub.comapEndMatrix t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem dim_map_add_dim_le_of_le_ker (f : M.toSubmoduleModel.endomorphismAlgebra) {A F : M.Sub ι} (h : F ≤ Sub.comapEnd f ⊥) :
    size2 (A.mapEnd f : M.Sub ι) + size2 F ≤ size2 (A ⊔ F) := by
  rw [dim_eq_endo_add_ker f (A ⊔ F)]
  exact add_le_add (dim_strictMono.monotone ((Sub.gc_mapEnd_comapEnd f).monotone_l le_sup_left))
    (dim_strictMono.monotone (le_inf le_sup_right h))

theorem dim_sup_map_sub_eq (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub ι) (B : M.Sub κ) :
    size2 (A.mapEndMatrix t ⊔ B : M.Sub κ) - size2 B = size2 A - size2 (A ⊓ B.comapEndMatrix t) := by
  have h := congrArg ENNReal.toReal (M.rel_sup_map_end_matrix_eq_comap t A B)
  rw [rel_toReal, rel_toReal, ValuedLattice.rel, ValuedLattice.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem map_entry_le_pow_matrix_map (t : Matrix Unit ι M.toSubmoduleModel.endomorphismAlgebra) (U : M.Sub Unit) (i : ι) :
    U.mapEnd (t () i) ≤ (U.pow ι).mapEndMatrix t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.mem_step_iff_fixed.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [endMatrixAction_apply, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end StrictMeasuredSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ)

theorem leading_space_map_eq (f : S.m.N.toSubmoduleModel.endomorphismAlgebra) :
    (S.leadingCoefficientSpace t).mapEnd f = Sub.mapEnd (f * S.m.a.G.prob (S.degreeBlock t)) ⊤ := (Sub.mapEnd_mul _ _ _).symm

theorem dim_gap_le_dim_shifted_map {a : WittPolynomials.WittMultiIndex dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel) ≤
      size2 (((S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))).mapEnd (S.m.a.G.prob (S.degreeBlock (t + a)))) := by
  rw [← Sub.mapEnd_mul, leading_space_map_eq, S.rho_leading_block_eq_mu, ← leading_space_map_eq]
  have h₁ := dim_eq_endo_add_ker (S.h.μ (MvPolynomial.monomial a 1)) (S.leadingCoefficientSpace t)
  have h₂ := dim_strictMono.monotone (inf_le_inf_left (S.leadingCoefficientSpace t) (S.mu_monomial_kernel_le_top_kernel h))
  linarith

theorem card_mul_dim_gap_le_dim_sup (𝒜 : Finset (WittPolynomials.WittMultiIndex dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    𝒜.card * (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel)) ≤
      size2 (𝒜.sup fun a => (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WittPolynomials.affineHeight2 (dep := dep) S.p) with
  | empty => simp [dim_bot]
  | insert a s has_transfer hBelowFind ih =>
    have kill : (s.sup fun a' => (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.comapEnd (S.m.a.G.prob (S.degreeBlock (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.gc_mapEnd_comapEnd _ _ _).1 <| by
      rw [← Sub.mapEnd_mul, leading_space_map_eq, S.rho_block_zero_of_ne_height_le (ne_of_mem_of_not_mem ha' has_transfer) (hBelowFind a' ha'), Sub.mapEnd_zero]
    have h₁ := dim_map_add_dim_le_of_le_ker (A := (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := dim_gap_le_dim_shifted_map S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem has_transfer, Nat.cast_succ]
    linarith

theorem monomial_map_le_low_weight (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WittPolynomials.WittMultiIndex dep}
    (ha : WittPolynomials.dualIndexWeight S.p 1 a < S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) :
    (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.sub2 {d | ∑ β, S.relativeDimensionGain d β < S.P.N - 2 * Fintype.card (WittPolynomials.CoordIndex dep)} := by
  refine (S.rho_monomial_map_le_weight_blocks a t).trans (S.m.a.G.sub_mono_on_support ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.relativeDimensionGain d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.mem_degreeBlock_iff_scaledDegree.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (one_le_prime_pow S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← weighted_degree_one_eq_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 8 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.eight_le_delta (Nat.cast_nonneg _)
  have hCoordCardNonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  show ∑ β, S.relativeDimensionGain d β < _
  linarith

theorem lattice_count_dim_gap_add_le (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).ncard *
        (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel)) + size2 (S.m.lift (S.X.CoordPolynomial S.P)) ≤
      size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.CoordPolynomial S.P) : S.m.N.Sub Unit) := by
  have fin := finite_weighted_region_indices (one_le_prime_pow S) 0 0 (S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)
  have hCardDeltaNonneg : 0 ≤ 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ := by have := S.eight_le_delta; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling := fun a ha β => by
    have h₁ := (weightedSimplex_coord_bounds _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (one_le_prime_pow S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ ≤ S.sizeCeiling := (sub_le_self _ hCardDeltaNonneg).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (one_le_prime_pow S β)))
  have lead := card_mul_dim_gap_le_dim_sup S t _ small
  set F := fin.toFinset.sup fun a => (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix := Finset.sup_le fun a ha =>
    map_entry_le_pow_matrix_map S.monomialActionMatrix _ ⟨a, (mem_period_points_zero_iff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have hSupLe := Finset.sup_le fun a ha => monomial_map_le_low_weight S t ht (mem_period_points_zero_iff.1 (fin.mem_toFinset.1 ha))
  have hInfEqBot : F ⊓ S.m.lift (S.X.CoordPolynomial S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf hSupLe S.lift_exceptional_le_high_degrees).trans ?_
    rw [← respectsWeights.sub_inter, ← S.m.a.G.sub_empty]
    exact S.m.a.G.sub_mono_on_support fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := dim_sup_add_dim_inf F (S.m.lift (S.X.CoordPolynomial S.P))
  have mono := dim_strictMono.monotone (sup_le_sup_right inside (S.m.lift (S.X.CoordPolynomial S.P)))
  rw [hInfEqBot, dim_bot] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
