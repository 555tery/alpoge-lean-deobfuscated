/- Reading edition
Defines witnesses bounding prime-weighted defects against degree for a subobject, and
shows they persist under replication, padding with top, maps, kernels and comaps at an
explicit logarithmic cost.
-/

module

public import P.Auxiliary.G.GraphPreimageDegreeEstimates
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem width_replicate (S T : M.Sub ι) :
    ValuedLattice.dist2 (SubmoduleModel.Sub.stack fun _ : J => S : M.Sub (ι × J)) (SubmoduleModel.Sub.stack fun _ : J => T) =
      Fintype.card J * ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, ← pi_sup, ← pi_inf, FiniteRankModel.dim_prod,
      Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem width_top_sum (S T : M.Sub κ) :
    ValuedLattice.dist2 ((⊤ : M.Sub ι).blockSum S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).blockSum T) = ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, ← prod_sup, prod_inf_prod, FiniteRankModel.dim_sum, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def transferCost (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * sizeLogCost (m + n)

variable {A : ArithmeticModel} (d : DegreeTheory A) {I : Nat.Primes → Type}

structure DefectWitness (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.Generated S
  nonneg : ∀ P, 0 ≤ ε P
  weight_test_cost_bound : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  controlled_approx_of_same_point : ∀ P i, ValuedLattice.dist2 (A.red P S) (X P i) ≤ 2 * ε P

theorem deg_split_lower_bound {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : entriesBoundedBy (intMatrixCast ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.localDefect P t S * Real.log P - transferCost (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (commutant_bound_of_pow_sub t S) + d.deg (nsmul_eq_zero_of_mem_kernel t S) := by
  have hDisjointEmptyCase := d.adjustedDegree_add_defects_le_volume (LocalPointData.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.rationalVolume_le_of_entriesBoundedBy hS (zero_lt_one.trans_le hN) ht
  have rank : FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) ≤ Fintype.card κ :=
    (FiniteRankModel.dim_mono le_top).trans_eq (by rw [FiniteRankModel.dim_top, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.adjustedDegree_triv, mul_comm (Real.log _) (A.localDefect _ _ _)] at hDisjointEmptyCase
  rw [d.rationalVolume_intMatrixCast hS] at law
  rw [transferCost]
  linarith

namespace DefectWitness
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : DefectWitness d S X ε β) (le : β ≤ β') : DefectWitness d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.weight_test_cost_bound s).trans le, h.controlled_approx_of_same_point⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : DefectWitness d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    DefectWitness d S X' ε β :=
  ⟨h.word, h.nonneg, h.weight_test_cost_bound, fun P i => eq P i ▸ h.controlled_approx_of_same_point P i⟩

theorem neg_deg_le (h : DefectWitness d S X ε β) : -d.deg S ≤ β := by simpa using h.weight_test_cost_bound ∅

theorem val_sum_le_log_card (h : DefectWitness d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.weight_test_cost_bound s, d.nonpos S h.word]

theorem replicate2 (h : DefectWitness d S X ε β) (J : Type) [Fintype J] :
    DefectWitness d (SubmoduleModel.Sub.stack fun _ : J => S : A.M.Sub (ι × J)) (fun P i => SubmoduleModel.Sub.stack fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := generated_finite_product fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  weight_test_cost_bound s := by
    simp only [d.deg_stack fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.weight_test_cost_bound s) (Nat.cast_nonneg _)
  controlled_approx_of_same_point P i := by
    rw [red_stack, width_replicate, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.controlled_approx_of_same_point P i) (Nat.cast_nonneg _)

theorem top_sum (h : DefectWitness d S X ε β) (κ : Type) [Fintype κ] :
    DefectWitness d (blockSum2 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).blockSum (X P i)) ε β where
  word := generated_direct_sum generated_top h.word
  nonneg := h.nonneg
  weight_test_cost_bound s := by
    rw [d.blockSum _ _ generated_top h.word, d.deg_top, zero_add]
    exact h.weight_test_cost_bound s
  controlled_approx_of_same_point P i := by
    rw [blockSum2, A.red_add, red_top, width_top_sum]
    exact h.controlled_approx_of_same_point P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem commutant_bound_of_pow_sub (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    DefectWitness d (commutant_bound_of_pow_sub t S) (fun P i => (X P i).map (intMatrixCast _ t)) (fun P => ε P + A.localDefect P t S)
      (β + transferCost (Fintype.card ι) (Fintype.card κ) N) where
  word := generated_map _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  weight_test_cost_bound s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.weight_test_cost_bound s, deg_split_lower_bound d h.word t hN ht s, d.nonpos _ (generated_inf_ker t h.word)]
  controlled_approx_of_same_point P i := by
    linarith [red_image_kernel_dist_le P t S (X P i) (extendedLocalDefect_ne_top P (d.summable t S h.word)),
        h.controlled_approx_of_same_point P i,
      ValuedLattice.valDist_nonneg (A.red P (nsmul_eq_zero_of_mem_kernel t S)) (X P i ⊓ comap2 (intMatrixCast _ t) ⊥)]

theorem nsmul_eq_zero_of_mem_kernel (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    DefectWitness d (nsmul_eq_zero_of_mem_kernel t S) (fun P i => X P i ⊓ comap2 (intMatrixCast _ t) ⊥) (fun P =>
        ε P + A.localDefect P t S)
      (β + transferCost (Fintype.card ι) (Fintype.card κ) N) where
  word := generated_inf_ker t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  weight_test_cost_bound s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.weight_test_cost_bound s, deg_split_lower_bound d h.word t hN ht s, d.nonpos _ (generated_map (intMatrixCast ℚ t) h.word)]
  controlled_approx_of_same_point P i := by
    linarith [red_image_kernel_dist_le P t S (X P i) (extendedLocalDefect_ne_top P (d.summable t S h.word)),
        h.controlled_approx_of_same_point P i,
      ValuedLattice.valDist_nonneg (A.red P (ArithmeticModel.commutant_bound_of_pow_sub t S)) ((X P i).map
          (intMatrixCast _ t) : (A.res P).M.Sub κ)]

theorem comap2 (t : Matrix ι κ ℤ) (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    ∃ ε', DefectWitness d (S.comap2 (intMatrixCast ℚ t) : A.M.Sub κ) (fun P i => (X P i).comap2 (intMatrixCast _ t)) ε'
      (β + transferCost (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        transferCost (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : entriesBoundedBy (intMatrixCast ℚ (SupportReduction.binomialRowFactor t)) N := by
    rintro k (i | j)
    · simpa [SupportReduction.binomialRowFactor] using ht k i
    · by_cases h : k = j
      · simpa [SupportReduction.binomialRowFactor, h] using hN
      · simpa [SupportReduction.binomialRowFactor, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      intMatrixCast R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : entriesBoundedBy (intMatrixCast ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have hProjectionBound := ((h.top_sum κ).nsmul_eq_zero_of_mem_kernel (SupportReduction.binomialRowFactor t)
      hN gate).commutant_bound_of_pow_sub _ le_rfl proj
  simp only [ArithmeticModel.commutant_bound_of_pow_sub, SupportReduction.ker_graph_matrix_eq_graph, cast,
      SupportReduction.cast_graph_matrix, SupportReduction.map_fst_graph, Fintype.card_sum] at hProjectionBound
  exact ⟨_, hProjectionBound⟩

end DefectWitness
end PrimeDefects2
end AuxiliaryTheory
