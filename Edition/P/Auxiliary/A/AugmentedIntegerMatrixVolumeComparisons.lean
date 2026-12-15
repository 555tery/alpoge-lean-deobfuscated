/- Reading edition
Constructs augmented matrices from integer columns and scalar families, establishes
comparison and fullness properties, and derives volume formulas for determinant-one
transformations and block triangular matrices.
-/

module

public import P.Auxiliary.A.AsymptoticMatrixVolumeComparisons

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace AsymptoticFamilies
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {σ : UltrafilterScale} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section MatrixFamilyComparison
variable {X X' : SubFamily A σ} {t : X.MatrixFamily Unit} {t' : X'.MatrixFamily Unit}

def vectorTimesRow (v : ρ → ℤ) (t : X.MatrixFamily Unit) : X.MatrixFamily ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem vector_times_row_eq_mul (v : ρ → ℤ) (t : X.MatrixFamily Unit) : vectorTimesRow v t = fun J =>
    (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [vectorTimesRow, Matrix.mul_apply]

omit [Fintype ρ] in
theorem reducesTo.vectorTimesRow (h : reducesTo a X' t' X t) (v : ρ → ℤ) : reducesTo a X' (vectorTimesRow v t') X
    (vectorTimesRow v t) := by
  simpa only [vector_times_row_eq_mul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem MatrixExpBound.vectorTimesRow (h : MatrixExpBound σ a t) (v : ρ → ℤ) : MatrixExpBound σ a (vectorTimesRow v t) := by
  simpa only [vector_times_row_eq_mul, zero_add] using (matrix_exp_bound_const (of fun j (_ : Unit) =>
      (v j : ℚ))).mul (cube_bounded_const σ _) h

theorem compare_vector_times_top_row (v : ρ → ℤ) (φ : ℝ) :
    reducesTo 0 (SubFamily.top A σ Unit) (vectorTimesRow (X := SubFamily.top A σ Unit) v (scalarMatrix σ Unit φ))
        (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) := by
  refine ⟨_, matrix_exp_bound_const (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨mem_top2 _, ?_⟩⟩
  rw [vector_times_row_eq_mul, arithmeticAction_mul_apply, action_scalarMatrix, action_scalarMatrix, _root_.map_smul]

theorem compare_top_of_basis_rows [DecidableEq ρ] {φ : ℝ} {s : X.MatrixFamily ρ} (h : ∀ j, reducesTo a (SubFamily.top A σ Unit)
    (vectorTimesRow (X := SubFamily.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (scalarMatrix σ Unit φ)) X s) :
    reducesTo a (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) X s := by
  let col (j : ρ) := vectorTimesRow (X := SubFamily.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (scalarMatrix σ Unit φ)
  have one : ∀ j, reducesTo 0 (SubFamily.top A σ ρ) (fun J => col j J * selectionMatrix ℚ fun _ : Unit =>
      j) (SubFamily.top A σ Unit) (col j) :=
    fun j => .of_reindex (fun _ _ => j) fun J x _ => ⟨mem_top2 _, by rw [arithmeticAction_mul_apply, arithmeticAction_selection_apply]⟩
  have sum := reducesTo.sum2 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, vectorTimesRow, scalarMatrix, selectionMatrix, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end MatrixFamilyComparison

variable {X : κ → SubFamily A σ} {X' : κ' → SubFamily A σ} {t : ∀ i, (X i).MatrixFamily Unit} {t' : ∀ i, (X' i).MatrixFamily Unit}

def weightedColumnBlocks (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).MatrixFamily Unit) : (SubFamily.sigma2 X).MatrixFamily ρ :=
    sigmaMatrices fun i => vectorTimesRow (v · i) (t i)
abbrev augmentedSystem (ρ : Type) [Fintype ρ] (X : κ → SubFamily A σ) : SubFamily A σ :=
    (SubFamily.sigma2 X).append2 (SubFamily.top A σ ρ)
def joinShiftedUnit (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).MatrixFamily Unit) : (augmentedSystem ρ X).MatrixFamily ρ :=
  fun J => fromCols (weightedColumnBlocks v t J) (scalarMatrix σ ρ φ J)

theorem mem_augmented_system_iff {J : ℕ} {x} :
    x ∈ ((augmentedSystem ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (mem_top2 _)).trans SubFamily.mem_sigma_iff2

theorem compare_column_blocks_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) : reducesTo 0 (SubFamily.sigma2 X)
    (weightedColumnBlocks v t) (augmentedSystem ρ X) (joinShiftedUnit φ v t) :=
  .inl2 _ (SubFamily.top A σ ρ) _ _
theorem compare_top_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) : reducesTo 0 (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ)
    (augmentedSystem ρ X) (joinShiftedUnit φ v t) :=
  .inr2 _ (SubFamily.top A σ ρ) _ _
theorem compare_column_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    reducesTo 0 (X i) (vectorTimesRow (v · i) (t i)) (augmentedSystem ρ X) (joinShiftedUnit φ v t) :=
  (reducesTo.genericFiberProjection X (fun i => vectorTimesRow (v · i) (t i)) i).trans (compare_column_blocks_augmented φ v)
theorem full_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) : Full2 (augmentedSystem ρ X) (joinShiftedUnit φ v t) :=
    (compare_top_augmented φ v).intervalModel (full_scaled_identity φ)

theorem lowSup_le_pow {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : SubFamily A σ} {s : Y.MatrixFamily ρ}
    (h : ∀ i, reducesTo a (X i) (vectorTimesRow (v · i) (t i)) Y s) (h' : reducesTo a (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) Y s) :
    reducesTo a (augmentedSystem ρ X) (joinShiftedUnit φ v t) Y s :=
  (reducesTo.sigma2 h).append2 h'

theorem compare_augmented_top_of_exp_bound {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, MatrixExpBound σ c (t i)) (hc : -c ≤ φ) :
    reducesTo 0 (augmentedSystem ρ X) (joinShiftedUnit φ v t) (SubFamily.top A σ ρ) (scalarMatrix σ ρ (-c)) :=
  lowSup_le_pow (fun i => ((h i).vectorTimesRow _).compare_scaled_identity_of_bound) ((compare_scaled_identities _ _).mono (by linarith))

theorem compare_augmented_right_mul {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → reducesTo a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    reducesTo a (augmentedSystem ρ X') (joinShiftedUnit φ' (v * q) t') (augmentedSystem ρ X) (joinShiftedUnit φ v t) := by
  refine lowSup_le_pow (fun i' => ?_) (((compare_scaled_identities φ φ').mono hφ).trans (compare_top_augmented φ v))
  have term : ∀ i, reducesTo a (X' i') (fun J => (q i i' : ℚ) • vectorTimesRow (v · i) (t' i') J) (augmentedSystem ρ X)
      (joinShiftedUnit φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using reducesTo.topPath
    · have := (reducesTo.of_scalar (scalar_exp_bound_const σ (q i i')) fun _ => rfl).trans' ((h i i' hq).vectorTimesRow (v · i))
      rw [zero_add] at this
      exact this.trans (compare_column_augmented φ v i)
  convert reducesTo.sum2 Finset.univ term using 2 with J
  ext j k
  simp [vectorTimesRow, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem compare_augmented_append_identity [DecidableEq ρ] {X : κ ⊕ ρ → SubFamily A σ} {t : ∀ i,
    (X i).MatrixFamily Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, reducesTo 0 (X (.inr j)) (t (.inr j)) (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ))
    (h' : ∀ j, reducesTo 0 (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) (X (.inr j)) (t (.inr j))) :
    reducesTo 0 (augmentedSystem ρ X) (joinShiftedUnit φ' (fromCols v 1) t) (augmentedSystem ρ fun i =>
        X (.inl i)) (joinShiftedUnit φ v fun i => t (.inl i)) ∧
    reducesTo 0 (augmentedSystem ρ fun i => X (.inl i)) (joinShiftedUnit φ v fun i =>
        t (.inl i)) (augmentedSystem ρ X) (joinShiftedUnit φ' (fromCols v 1) t) := by
  refine ⟨lowSup_le_pow ?_ (((compare_scaled_identities φ φ').mono (by linarith)).trans (compare_top_augmented φ v)),
    lowSup_le_pow (fun i => compare_column_augmented φ' (fromCols v 1) (.inl i))
      (compare_top_of_basis_rows fun j => ((h' j).vectorTimesRow _).trans (compare_column_augmented φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact compare_column_augmented (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).vectorTimesRow _).trans (compare_vector_times_top_row _ φ)).trans (compare_top_augmented φ v)

theorem volume_le_of_det_one_left_mul (d : DegreeTheory A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    AsymptoticLE σ (volume3 d (augmentedSystem ρ X) (joinShiftedUnit φ (p * v) t)) (volume3 d (augmentedSystem ρ X)
        (joinShiftedUnit φ v t)) := by
  have le : reducesTo 0 (augmentedSystem ρ X) (joinShiftedUnit φ (p * v) t) (augmentedSystem ρ X) fun J =>
      intMatrixCast ℚ p * joinShiftedUnit φ v t J := by
    refine lowSup_le_pow (fun i => .trans (.of_eq2 fun J => ?_) ((compare_column_augmented φ v i).mul fun _ => intMatrixCast ℚ p))
      (.trans ⟨_, matrix_exp_bound_const (intMatrixCast ℚ p'), .of_forall fun J x _ => ⟨mem_top2 _, ?_⟩⟩
        ((compare_top_augmented φ v).mul fun _ => intMatrixCast ℚ p))
    · ext j k
      simp [vectorTimesRow, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : intMatrixCast ℚ p * intMatrixCast ℚ p' = 1 := by
        rw [intMatrixCast, intMatrixCast, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arithmeticAction_mul_apply, action_scalarMatrix, action_scalarMatrix, _root_.map_smul,
          arithmeticAction_comp_apply, this, arithmeticAction_one_apply]
  have hDetOne2 : (intMatrixCast ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.volume_le_of_zero_error d (full_augmented φ _)).trans fun ε hε => ?_
  filter_upwards [full_augmented (t := t) φ v, eventually_const_le_mul_scale σ 0 hε] with J full hIndexJ
  rw [volume3, d.rationalVolume_mul_of_surjective ((augmentedSystem ρ X).word J) full (hDetOne2 ▸ one_ne_zero), hDetOne2]
  simpa [volume3] using hIndexJ

theorem volume_augmented_block_triangular (d : DegreeTheory A) {X : κ ⊕ κ' → SubFamily A σ} (t : ∀ i, (X i).MatrixFamily Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    volume3 d (augmentedSystem (ρ ⊕ ρ') X) (joinShiftedUnit φ (fromBlocks v w 0 v') t) J =
      volume3 d ((augmentedSystem ρ fun i => X (.inl i)).append2 (augmentedSystem ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (joinShiftedUnit φ v (fun i => t (.inl i)) J) (fromCols (weightedColumnBlocks w (fun i => t (.inr i)) J) 0) 0
          (joinShiftedUnit φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine height_reindex_eq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (SubFamily.word _ J) (fun x => ?_) ?_
  · refine mem_augmented_system_iff.trans (Sum.forall.trans (mem_prod2.trans ?_).symm)
    exact and_congr (mem_augmented_system_iff (X := fun i => X (.inl i))) (mem_augmented_system_iff (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [joinShiftedUnit, weightedColumnBlocks, sigmaMatrices, vectorTimesRow, scalarMatrix_apply]

end AsymptoticFamilies
end AuxiliaryTheory
