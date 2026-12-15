/- Reading edition
Establishes lattice and relative dimension bounds for matrix column images and relates
their spans to submodules in corresponding rank realizations.
-/

module

public import P.Auxiliary.A.AdaptedPathRealizations
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
open SubmoduleModel SubmoduleModel.Sub

section span2
variable {M : SubmoduleModel.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem vectorImage_mono (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : mapVector v U ≤ mapVector v U' := map_mono2 _ h

theorem mapVector_sup (v : σ → ℚ) (U U' : M.Sub Unit) : mapVector v (U ⊔ U') = mapVector v U ⊔ mapVector v U' := Sub.map_sup2 _ _ _

theorem map_vector_le_pow2 (v : σ → ℚ) (U : M.Sub Unit) : mapVector v U ≤ pow σ U := by
  simpa only [pow_unit, mapVector] using map_pow_le (Matrix.of fun i (_ : Unit) => v i) U

theorem mapVector_zero_eq_bot (U : M.Sub Unit) : mapVector (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (map_le_iff_le_comap3.2 (le_top.trans (comap_zero2 _).ge))

theorem pow_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.mem_step_iff_fixed.2 fun i => h (Sub.mem_step_iff_fixed.1 hx i)

theorem map_vector_le_column_span (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : mapVector (fun m => q m i) (U i) ≤ span2 q U :=
  le_sup (f := fun i => mapVector (fun m => q m i) (U i)) (mem_univ i)

theorem sigmaMatrices_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : span2 q U ≤ span2 q U' :=
  sup_mono_fun fun i _ => vectorImage_mono _ (h i)

theorem sigmaMatrices_le_pow (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    span2 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (vectorImage_mono _ (h i)).trans (map_vector_le_pow2 _ _)

theorem mapVector_sup_le_sup_pow (v : σ → ℚ) (U K : M.Sub Unit) : mapVector v (U ⊔ K) ≤ mapVector v U ⊔ pow σ K := by
  rw [mapVector_sup]
  exact sup_le_sup_left (map_vector_le_pow2 _ _) _

theorem sigmaMatrices_sup_congr {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, mapVector (fun m => q m i) (U i) ⊔ T = mapVector (fun m => q' m i) (U' i) ⊔ T) : span2 q U ⊔ T = span2 q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (map_vector_le_column_span q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (map_vector_le_column_span q U i) T))

theorem span_fromCols (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    span2 (Matrix.fromCols q q') (Sum.elim U U') = span2 q U ⊔ span2 q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (map_vector_le_column_span q U _), le_sup_of_le_right (map_vector_le_column_span q' U' _)]
  · exact map_vector_le_column_span (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact map_vector_le_column_span (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem row_constraints_one_const (K : M.Sub Unit) : importedIteratedJumpAckermannBound (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine ext2 fun x => ?_
  rw [importedIteratedJumpAckermannBound, mem_finset_inf, Sub.mem_step_iff_fixed]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← arithmeticAction_of_selection_entries (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact mem_comap2

theorem span_one (U : M.Sub Unit) : span2 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (sigmaMatrices_le_pow _ fun _ => le_rfl) ?_
  rw [← row_constraints_one_const]
  refine inf_comap_le_of_sum_eq_one _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j =>
      map_vector_le_column_span 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem pow_sup (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
  rw [← span_one, ← span_one U]
  exact Finset.sup_le fun j _ => (mapVector_sup_le_sup_pow _ _ _).trans (sup_le_sup_right (map_vector_le_column_span 1 (fun _ => U) j) _)
end span2

section rel
variable (M : MeasuredSystem.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_sup_le_add2 (A B C : M.toSubmoduleModel.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.rel_triangle _ (C ⊔ B) _).trans (add_le_add (M.rel_sup_le _ _ _) (M.rel_sup_left_comm _ _).le)

theorem rel_finset_sup_le_sum2 {J : Type} (s : Finset J) (A : J → M.toSubmoduleModel.Sub σ) (C : M.toSubmoduleModel.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_sup_le_add2 M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_sigmaMatrices_le_sum (q : Matrix σ ι ℚ) (U X : ι → M.toSubmoduleModel.Sub Unit) {T : M.toSubmoduleModel.Sub σ}
    (h : ∀ i, mapVector (fun m => q m i) (X i) ≤ T) : M.rel (span2 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_finset_sup_le_sum2 M _ _ _).trans
    (sum_le_sum fun i _ => (M.rel_anti_right _ (h i)).trans (M.rel_map_le _ _ _))
end rel

section RationalSubmoduleSystems
variable {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B)
    {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_sup_column_images (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toSubmoduleModel.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => mapVector (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => mapVector (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, mapVector (fun m => q m i) (U i) ≤ pow σ A := fun i => (vectorImage_mono _ (hA i)).trans (map_vector_le_pow2 _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.read_pow_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.read_inf _ _ _ le_sup_right (sup_le (up j) (pow_mono hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (pow_mono hBA)), ih]
    exact congrArg (· ⊔ _) (W.read_map _ _ (by rw [pow_unit]; exact hB j) (by rw [pow_unit]; exact hA j))

theorem dim_columnSpan_eq_rel (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toSubmoduleModel.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : FiniteRankModel.size2 (columnSpan v fun i => W.read Unit (U i)) =
      (M.rel (span2 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.rel_read_eq _ _ _ le_sup_right (sup_le (sigmaMatrices_le_pow _ hA) (pow_mono hBA)) le_rfl (pow_mono hBA), span2,
    read_sup_column_images W hBA _ hB hA, W.read_pow_bot, columnSpan, ← Finset.sup_univ_eq_iSup]
  rfl
end RationalSubmoduleSystems

section RankRealizations
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} {ρ : RankRealization r} {ρ' : RankRealization r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_unit_eq2 (ρ : RankRealization r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [RankRealization.low]

theorem corresponding_pow_kernel (k : R) : RankRealization.CorrespondingSubmodules ρ ρ' (fun _ : Unit =>
    k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := RankRealization.CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [eq_of_isEmpty (_ ⊓ _) ⊥, eq_of_isEmpty (_ ⊓ _) ⊥, Sub.map_bot2, Sub.map_bot2, bot_sup_eq, bot_sup_eq, low_unit_eq2,
    low_unit_eq2] at this

theorem corresponding_sigmaMatrices_sup {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, RankRealization.CorrespondingSubmodules ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    RankRealization.CorrespondingSubmodules ρ ρ' (fun _ : Unit => k) σ (span2 q U ⊔ pow σ (ρ.K k)) (span2 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [span2, span2]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using corresponding_pow_kernel k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (mapVector _ (U' j))]
    refine .sup ?_ ih
    simpa only [low_unit_eq2, mapVector] using (h j).map (Matrix.of fun m _ => q m j)
end RankRealizations

end AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
