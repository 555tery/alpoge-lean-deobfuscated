/- Reading edition
Constructs filtrations from diagonal block presentations, proves independence of
presentation and equivariance, and computes norms and Gram pairings for finitely generated
blocks.
-/

module
public import P.CoordinateModels.G.GeneratorLevelReductionAndProjection
public import P.CoordinateModels.C.CoordinateRandomVariablesOfBlocks
import P.CoordinateModels.W.WeightedCoordinateGramSums
import P.CoordinateModels.F.FiniteCoordinateDiagonalization

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
namespace Scheme2
variable (S : Scheme2 D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def diagonalGeneratorSum (g : LinearGroup p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  coneSum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (coordForm ι (PrimeCoordinates.survives g l))

open Classical in
def finiteBlockFiltration (N : Condition p m) : W.M.F :=
  if h : ∃ q : LinearGroup p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = diagonal2 q.1 q.2.2 then
    S.diagonalGeneratorSum γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : isWindowWeight p γ) {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ} {N N' : Condition p m}
include hγ

private theorem diagonalGeneratorSum_pad_zero (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.diagonalGeneratorSum γ ι g j = S.diagonalGeneratorSum γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((WeightedCoordinateSums.weighted_box_sum_reindex_embedding S (coord_forms_nondegenerate g d') hγ
      (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (finsetBoxSum_congr fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem level_mul_le_gram_of_line_le (hj : ∀ l, j l ≤ m + 1) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : linearCombo a i ≤ diagonal2 g j) : i * logInner p γ γ ≤ pairing2 (S.G γ (m + 1) i (coordForm ι a))
        (S.diagonalGeneratorSum γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := fg_iff_le_low.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := WeightedCoordinateSums.mem_low_iff.2 fun l hl =>
    WeightedCoordinateSums.mem_low_iff.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [diagonal_pad_zero (le_max_left d d₀)] at h
  rw [S.diagonalGeneratorSum_pad_zero hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have hLow := nondegenerate_of_primitive (ι := ι) ha
  rw [WeightedCoordinateSums.eval_eq_sum_transformed_basis low] at hLow ⊢
  exact WeightedCoordinateSums.linear_combination_gram_lower_bound S (coord_forms_nondegenerate g _) hγ hj' hi
      ((linePoint_le_diagonal_iff hj' hi).1 h).1 hLow
theorem norm_sq_diagonalGeneratorSum (hj : ∀ l, j l ≤ m + 1) : norm2 (S.diagonalGeneratorSum γ ι g j) ^ 2 =
    logInner p γ γ * logRelIndex (diagonal2 g j) ⊥ := by
  rw [← inner_self, logIndex_diagonal hj, diagonalGeneratorSum, WeightedCoordinateSums.gram_weighted_box_sums S
      (coord_forms_nondegenerate g d) hγ hγ hj hj]
  simp only [min_self]

private theorem le_gram_of_diagonal_le {g' : LinearGroup p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : diagonal2 g j ≤ diagonal2 g' j') :
    logInner p γ γ * logRelIndex (diagonal2 g j) ⊥ ≤ pairing2 (S.diagonalGeneratorSum γ ι g j) (S.diagonalGeneratorSum γ ι g' j') := by
  rw [inner_comm, logIndex_diagonal hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_inner_le_inner_finset_box_sum _ _ _)
  rw [inner_comm]
  exact S.level_mul_le_gram_of_line_le hγ hj' (basis_isPrimitive g l) (hj l) ((le_iSup (fun l : Fin d =>
      linearCombo (PrimeCoordinates.survives g l) (j l)) l).trans le)

private theorem diagonalGeneratorSum_eq_of_eq {g' : LinearGroup p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : diagonal2 g j = diagonal2 g' j') : S.diagonalGeneratorSum γ ι g j =
        S.diagonalGeneratorSum γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_norm_sq_sub_inner, S.norm_sq_diagonalGeneratorSum hγ hj, S.norm_sq_diagonalGeneratorSum hγ hj', ← e]
  linarith [S.le_gram_of_diagonal_le (ι := ι) hγ hj hj' e.le]

theorem finiteBlockFiltration_diagonal (hj : ∀ l, j l ≤ m + 1) : S.finiteBlockFiltration γ ι (diagonal2 g j) =
    S.diagonalGeneratorSum γ ι g j := by
  have ex : ∃ q : LinearGroup p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ diagonal2 g j = diagonal2 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [finiteBlockFiltration, dite_eq_left ex]
  exact S.diagonalGeneratorSum_eq_of_eq hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem finiteBlockFiltration_bot : S.finiteBlockFiltration γ ι (⊥ : Condition p m) = 0 := by
  rw [show (⊥ : Condition p m) = diagonal2 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.finiteBlockFiltration_diagonal hγ fun l => l.elim0, diagonalGeneratorSum, Finset.univ_eq_empty, finsetBoxSum_empty]
theorem finiteBlockFiltration_linePoint {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.finiteBlockFiltration γ ι (linearCombo a i) = S.G γ (m + 1) i (coordForm ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : linearCombo (PrimeCoordinates.survives g 0) i = diagonal2 g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => linearCombo (PrimeCoordinates.survives g l) i)).symm
  rw [line, S.finiteBlockFiltration_diagonal hγ fun _ => hi, diagonalGeneratorSum, Finset.univ_unique, finsetBoxSum_singleton]
  rfl
theorem finiteBlockFiltration_properties (h : N.FG) : InFixedPolar (S.finiteBlockFiltration γ ι N) ∧
    Invariant2 (restrictedCoords ι N) (S.finiteBlockFiltration γ ι N) ∧
    norm2 (S.finiteBlockFiltration γ ι N) ^ 2 = logInner p γ γ * logRelIndex N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := WeightedCoordinateSums.exists_diagonal_of_fg h
  rw [S.finiteBlockFiltration_diagonal hγ hj]
  refine ⟨(WeightedCoordinateSums.weighted_box_sum_polar_and_fixed S (coord_forms_nondegenerate g d) hγ hj).1,
      (stabilizer_fixed_closed_subcone _).1.coneSum fun l _ => ?_, S.norm_sq_diagonalGeneratorSum hγ hj⟩
  exact (S.generator_fixed_by_reduced_stabilizer hγ (hj l) (nondegenerate_of_primitive (basis_isPrimitive g l))).mono fun ω ω' e =>
    congrFun ((diagonal_determinedBy_iff hj).2 ω ω' e) l
theorem smul_finiteBlockFiltration (h : N.FG) (g : LinearGroup p m) : rho2 _ ι g • S.finiteBlockFiltration γ ι N =
    S.finiteBlockFiltration γ ι (modularAction g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := WeightedCoordinateSums.exists_diagonal_of_fg h
  rw [act_diagonal, S.finiteBlockFiltration_diagonal hγ hj, S.finiteBlockFiltration_diagonal hγ hj,
      diagonalGeneratorSum, smul_finset_box_sum]
  refine finsetBoxSum_congr fun l _ => ?_
  rw [(S.up_symmetric hγ (hj l)).eqv _ _ (nondegenerate_of_primitive (basis_isPrimitive g' l)), rename_coordForm]
  rfl
theorem le_gram_of_block_le (h : N'.FG) (le : N ≤ N') : logInner p γ γ * logRelIndex N ⊥ ≤ pairing2
    (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := WeightedCoordinateSums.exists_diagonal_of_fg (fg_of_le h le)
  obtain ⟨g', d', j', hj', rfl⟩ := WeightedCoordinateSums.exists_diagonal_of_fg h
  rw [S.finiteBlockFiltration_diagonal hγ hj, S.finiteBlockFiltration_diagonal hγ hj']
  exact S.le_gram_of_diagonal_le hγ hj hj' le
theorem gram_finiteBlockFiltration_low {γ' : ℝ → ℝ≥0} (hγ' : isWindowWeight p γ') (le : N ≤ low p m d) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ' ι (low p m d)) = logInner p γ γ' * logRelIndex N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_nat_cutoff_of_le_atTop le
  rw [WeightedCoordinateSums.low_eq_diagonal hg hg', S.finiteBlockFiltration_diagonal hγ hj,
      S.finiteBlockFiltration_diagonal hγ' fun _ => le_rfl, logIndex_diagonal hj, diagonalGeneratorSum,
      diagonalGeneratorSum,
    WeightedCoordinateSums.gram_weighted_box_sums S (coord_forms_nondegenerate g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem gram_nonneg_of_finite_coord_fixed (h : N.FG) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) :
    0 ≤ pairing2 (S.finiteBlockFiltration γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := WeightedCoordinateSums.exists_diagonal_of_fg h
  rw [S.finiteBlockFiltration_diagonal hγ hj, inner_comm]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (sum_inner_le_inner_finset_box_sum _ _ _)
  rw [inner_comm]
  exact gram_nonneg_of_le_self (S.up_symmetric hγ (hj l)) (S.generator_mono hγ hγ le_rfl le_rfl (hj l))
      (nondegenerate_of_primitive (basis_isPrimitive g l)) hu
theorem gram_initial_partition_finiteBlock (h : N ≤ low p m d) :
    pairing2 (partitionValue W (restrictTo (initialCoordSet (p ^ (m + 1)) ι d))) (S.finiteBlockFiltration γ ι N) =
        logIntegral p γ * logRelIndex N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_nat_cutoff_of_le_atTop h
  rw [S.finiteBlockFiltration_diagonal hγ hj, logIndex_diagonal hj, partitionElement_eq_of_refines
      (WeightedCoordinateSums.initial_coords_mutually_determined hg hg').1
      (WeightedCoordinateSums.initial_coords_mutually_determined hg hg').2, diagonalGeneratorSum,
    WeightedCoordinateSums.gram_partition_weighted_box_sum S (coord_forms_nondegenerate g d) hγ hj]

end Scheme2
end AuxiliaryTheory.CoordinateModels
