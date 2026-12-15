/- Reading edition
Develops coordinate descriptions of column spans, bounds relative dimension by
contributions from individual columns, and computes the dimension of an identity matrix
span.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportA
public import P.AdditionalResults.S.SingleModuleReexportJ
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalEnvelopeEstimates
universe u
open SubmoduleModel SubmoduleModel.Sub

section PP
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem mapVector_le_columnSpan (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).mapVector (fun j => v j i) ≤ span_bounded_elements_eq_top v U :=
  Finset.le_sup (f := fun i => (U i).mapVector fun j => v j i) (Finset.mem_univ i)

theorem shift_span_le {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).mapVector (fun j => v j i) ≤ B) : span_bounded_elements_eq_top v U ≤ B := Finset.sup_le fun i _ => h i

theorem shift_span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    span_bounded_elements_eq_top v U ≤ span_bounded_elements_eq_top v V :=
  shift_span_le fun i => (vectorImage_mono _ (h i)).trans (mapVector_le_columnSpan v V i)

theorem columnSpan_fromCols (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    span_bounded_elements_eq_top (Matrix.fromCols v v') U = span_bounded_elements_eq_top v (fun i =>
        U (.inl i)) ⊔ span_bounded_elements_eq_top v' fun i => U (.inr i) := by
  refine le_antisymm (shift_span_le ?_) (sup_le (shift_span_le fun i => ?_) (shift_span_le fun i => ?_))
  · rintro (i | i)
    · exact (mapVector_le_columnSpan v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (mapVector_le_columnSpan v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact mapVector_le_columnSpan (Matrix.fromCols v v') U (.inl i)
  · exact mapVector_le_columnSpan (Matrix.fromCols v v') U (.inr i)

theorem mapVector_le_pow (v : ρ → R) (U : M.Sub Unit) : U.mapVector v ≤ U.pow ρ := by
  have h := map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

theorem mem_columnSpan_one [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (span_bounded_elements_eq_top (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : span_bounded_elements_eq_top (1 : Matrix ρ ρ R) U ≤ (U j).comap2 (coordinateMatrix R fun _ =>
        j) := shift_span_le fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_vectorImage.1 hy
      rw [mem_comap_coordinateMatrix]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact mem_comap_coordinateMatrix.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => mapVector_le_columnSpan 1 U i (mem_vectorImage.2 ⟨x i, h i, rfl⟩)

theorem columnSpan_one_inf_pow [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    span_bounded_elements_eq_top (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = span_bounded_elements_eq_top 1 fun j => V ⊓ U j :=
  ext2 fun x => by
    simp only [mem_inf2, mem_columnSpan_one, mem_step_iff_fixed]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem rightInvertible_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStandardBasisColumns v) : IsRightInvertible v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_sup_le_add2 (A A' B : M.toSubmoduleModel.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.rel_submodular A A' B)

theorem rel_columnSpan_le_sum (v : Matrix ρ κ R) (U : κ → M.toSubmoduleModel.Sub Unit) (B : M.toSubmoduleModel.Sub ρ) :
    M.rel (span_bounded_elements_eq_top v U) B ≤ ∑ i, M.rel ((U i).mapVector fun j => v j i) B := by
  classical
  unfold span_bounded_elements_eq_top
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (rel_sup_le_add2 M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_rel_succ_eq_rel {A : ℕ → M.toSubmoduleModel.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_self]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ρ : Type} [Fintype ρ]

theorem sigmaTensor_eq_columnSpan_one [DecidableEq ρ] (U : ρ → M.Sub Unit) : LocalModels.productSub U =
    span_bounded_elements_eq_top (1 : Matrix ρ ρ K) U := by
  have e : LocalModels.productSub U = ⨅ j, (U j).comap2 (coordinateMatrix K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => mem_columnSpan_one.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact mem_comap_coordinateMatrix.1 (iInf_le (fun j => (U j).comap2 (coordinateMatrix K fun _ : Unit => j)) j hx)
  · exact mem_comap_coordinateMatrix.2 (mem_columnSpan_one.1 hx j)

theorem dim_sup_sub_antitone {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FiniteRankModel.size2 (B ⊔ C) - FiniteRankModel.size2 B ≤ FiniteRankModel.size2 (A ⊔ C) - FiniteRankModel.size2 A := by
  have h₁ := ValuedLattice.rel_anti_right C h
  rwa [ValuedLattice.rel_eq_val_sup_sub, ValuedLattice.rel_eq_val_sup_sub, sup_comm C, sup_comm C] at h₁

theorem dim_sup_mapVector_sub_le (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.mapVector v ≤ B) :
    FiniteRankModel.size2 (B ⊔ U'.mapVector v) - FiniteRankModel.size2 B ≤ FiniteRankModel.size2 U' - FiniteRankModel.size2 U := by
  refine (dim_sup_sub_antitone hB _).trans ?_
  rw [sup_eq_right.2 (vectorImage_mono v h), ← FiniteRankModel.rel_toReal_eq_dim_sub (vectorImage_mono v h),
      ← FiniteRankModel.rel_toReal_eq_dim_sub h]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (M.toMeasuredSystem.rel_map_le _ _ _)

theorem dim_columnSpan_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top (1 : Matrix ρ ρ K) U) = ∑ j, FiniteRankModel.size2 (U j) := by
  unfold span_bounded_elements_eq_top
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [FiniteRankModel.dim_bot]
  | insert i s hi ih =>
    have hcol : FiniteRankModel.size2 (M := M) ((U i).mapVector fun j => (1 : Matrix ρ ρ K) j i) = FiniteRankModel.size2 (U i) := by
      have hs : coordinateMatrix K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [coordinateMatrix_mul]
      have := FiniteRankModel.dim_eq_map_add_ker (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [comap_bot_of_leftInverse hs, inf_bot_eq, FiniteRankModel.dim_bot, add_zero] at this
      exact this.symm
    have hSupLe : (s.sup fun k => (U k).mapVector fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).comap2 (coordinateMatrix K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := mem_vectorImage.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine mem_comap_coordinateMatrix.2 (Sub.mem_bot2.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).mapVector fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).mapVector fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := mem_vectorImage.1 hy.1
      have h₀ := congrFun (Sub.mem_bot2.1 (mem_comap_coordinateMatrix.1 (hSupLe hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.mem_bot2.2 ?_
      funext
      simp [h₀]
    have hDimMap := FiniteRankModel.dim_sup_add_dim_inf (M := M) ((U i).mapVector fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).mapVector fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, FiniteRankModel.dim_bot, add_zero, hcol, ih] at hDimMap
    rw [Finset.sup_insert, Finset.sum_insert hi, hDimMap]
end FiniteRankModel

end LocalEnvelopeEstimates
end AuxiliaryTheory
