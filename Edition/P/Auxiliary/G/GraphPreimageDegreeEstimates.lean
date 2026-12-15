/- Reading edition
Identifies a restricted matrix graph with its projected preimage, bounds dimension changes
under reduction, and derives a lower bound for the preimage’s adjusted degree.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
import P.Auxiliary.R.RestrictedHeightEstimates
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def binomialRowFactor {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_graph_matrix (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : intMatrixCast R (binomialRowFactor t) =
    binomialRowFactor (intMatrixCast R t) := by
  ext k (i | j) <;> simp [binomialRowFactor, one_apply]

section Graph
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev evalGraphClosure : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).blockSum Λ ⊓ comap2 (binomialRowFactor t) ⊥

omit [DecidableEq ι] in
theorem mem_endGraph {x : ι ⊕ κ → M.W} : x ∈ (evalGraphClosure t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ act2 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [mem_inf2, mem_prod2, mem_top2, true_and, mem_comap2, mem_bot2, binomialRowFactor, arithmeticAction_fromCols,
      arithmeticAction_neg_apply, arithmeticAction_one_apply,
    add_neg_eq_zero]

theorem map_fst_graph : (evalGraphClosure t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap2 t := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_endGraph, mem_comap2, arithmeticAction_fromCols, arithmeticAction_one_apply,
      arithmeticAction_zero_apply, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (act2 M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem graph_inf_ker_fst : evalGraphClosure t Λ ⊓ comap2 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => mem_bot2.2 ?_
  obtain ⟨hx, h₀⟩ := mem_inf2.1 hx
  rw [mem_comap2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero] at h₀
  have h₁ := ((mem_endGraph t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem dim_graph_eq_dim_comap : FiniteRankModel.size2 (evalGraphClosure t Λ) = FiniteRankModel.size2 (M := M) (Λ.comap2 t) := by
  rw [FiniteRankModel.dim_eq_map_add_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), map_fst_graph,
      graph_inf_ker_fst, FiniteRankModel.dim_bot, add_zero]

omit [DecidableEq ι] in
theorem map_graph_matrix_eq_top (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).blockSum Λ).map (binomialRowFactor t) = ⊤ := by
  rw [binomialRowFactor, map_blockSum_fromCols, h, top_sup_eq]
end Graph

variable {A : ArithmeticModel} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem ker_graph_matrix_eq_graph (Λ : A.M.Sub κ) : nsmul_eq_zero_of_mem_kernel (binomialRowFactor t) (blockSum2 ⊤ Λ) =
    evalGraphClosure (intMatrixCast ℚ t) Λ := by
  rw [nsmul_eq_zero_of_mem_kernel, cast_graph_matrix]

theorem dim_comap_red_sub_le_localDefect (d : DegreeTheory A) (hΛ : A.Generated Λ) (P : Nat.Primes) :
    FiniteRankModel.size2 (M := (A.res P).M) ((A.red P Λ).comap2 (intMatrixCast _ t)) - FiniteRankModel.size2 (M :=
        A.M) (Λ.comap2 (intMatrixCast ℚ t)) ≤
      A.localDefect P (binomialRowFactor t) (blockSum2 ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.red_shift_bounds P (binomialRowFactor t) (blockSum2 ⊤ Λ)
  have image := ENNReal.toReal_mono (extendedLocalDefect_ne_top P (d.summable (binomialRowFactor t) _
      (generated_direct_sum generated_top hΛ))) hrel
  have below := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (binomialRowFactor t)) (blockSum2 (⊤ : A.M.Sub ι) Λ)
  have above := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast (algClosureZMod P) (binomialRowFactor t))
      (A.red P (blockSum2 (⊤ : A.M.Sub ι) Λ))
  rw [FiniteRankModel.rel_toReal_eq_dim_sub hle, A.dim_red, ← localDefect_eq_toReal] at image
  rw [A.dim_red] at above
  rw [← dim_graph_eq_dim_comap, ← dim_graph_eq_dim_comap, evalGraphClosure, evalGraphClosure, ← cast_graph_matrix,
      ← cast_graph_matrix, ← red_top P, ← A.red_add]
  linarith

variable (d : DegreeTheory A) (ν : LocalPointData A)

theorem adjustedDegree_graph_le_comap (hΛ : A.Generated Λ) : d.adjustedDegree2 ν (nsmul_eq_zero_of_mem_kernel
    (binomialRowFactor t) (blockSum2 ⊤ Λ)) ≤
    d.adjustedDegree2 ν (Λ.comap2 (intMatrixCast ℚ t) : A.M.Sub ι) + sizeLogCost (Fintype.card ι + Fintype.card κ) := by
  have hK := generated_inf_ker (binomialRowFactor t) (generated_direct_sum generated_top hΛ)
  have cast : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have volume3 := d.adjustedDegree_add_defects_le_volume ν (fromCols (1 : Matrix ι ι ℤ) (0 :
      Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.height_fst_le hK
  rw [← cast, d.rationalVolume_intMatrixCast hK] at cut
  rw [ker_graph_matrix_eq_graph] at volume3 cut ⊢
  rw [nsmul_eq_zero_of_mem_kernel, commutant_bound_of_pow_sub, cast, graph_inf_ker_fst, map_fst_graph,
      d.adjustedDegree_bot, Finset.sum_empty] at volume3
  linarith

def exponent_le_vanishing_bound (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * sizeLogCost (m + 2 * n)

theorem adjustedDegree_comap_ge (hΛ : A.Generated Λ) {N : ℝ} (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N)
    (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.adjustedDegree2 ν Λ - d.adjustedDegree2 ν (commutant_bound_of_pow_sub (binomialRowFactor t) (blockSum2 ⊤ Λ)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (binomialRowFactor t) (blockSum2 ⊤ Λ) -
      exponent_le_vanishing_bound (Fintype.card ι) (Fintype.card κ) N ≤ d.adjustedDegree2 ν (Λ.comap2
          (intMatrixCast ℚ t) : A.M.Sub ι) := by
  have hS : A.Generated (blockSum2 (⊤ : A.M.Sub ι) Λ) := generated_direct_sum generated_top hΛ
  have norm : entriesBoundedBy (intMatrixCast ℚ (binomialRowFactor t)) N := by
    rintro k (i | j)
    · simpa [binomialRowFactor] using ht k i
    · by_cases h : k = j
      · simpa [binomialRowFactor, h] using hN
      · simpa [binomialRowFactor, h] using zero_le_one.trans hN
  have volume3 := d.adjustedDegree_add_defects_le_volume ν (binomialRowFactor t) hS s hs
  have law := d.rationalVolume_le_of_entriesBoundedBy hS (zero_lt_one.trans_le hN) norm
  have cut := adjustedDegree_graph_le_comap t d ν hΛ
  have rank : FiniteRankModel.size2 (commutant_bound_of_pow_sub (binomialRowFactor t) (blockSum2 ⊤ Λ)) ≤ Fintype.card κ :=
    (FiniteRankModel.dim_mono le_top).trans_eq (by rw [FiniteRankModel.dim_top, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : sizeLogCost (Fintype.card ι + Fintype.card κ) ≤ sizeLogCost (Fintype.card ι + 2 * Fintype.card κ) :=
      sizeLogCost_mono (by omega)
  rw [d.rationalVolume_intMatrixCast hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.adjustedDegree_blockSum ν generated_top hΛ, d.adjustedDegree_top, zero_add] at volume3
  rw [exponent_le_vanishing_bound]
  linarith

end SupportReduction
end AuxiliaryTheory
