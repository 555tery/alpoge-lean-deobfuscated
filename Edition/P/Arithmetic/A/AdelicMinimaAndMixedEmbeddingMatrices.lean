/- Reading edition
Establishes additive closure of admissible vectors, realization of minima by initial
columns, bounded row expansions using maximal minors, and determinant and coordinate
bounds for mixed embeddings.
-/

import P.Arithmetic.S.SuccessiveMinimaAndLocalLatticeIndices

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace AdmissibleSetsAreSubgroups

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem add_le_one_of_le_one {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem neg_le_one_of_le_one {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end AdmissibleSetsAreSubgroups

open AdmissibleSetsAreSubgroups in
theorem admissible_sets_are_subgroups : AdmissibleSetsAreSubgroups := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := integralLattice2 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := restrictedAdmissibleVectors M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact add_le_one_of_le_one (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact neg_le_one_of_le_one (ha w l)
  · rintro a b ⟨haMem22, hao⟩ ⟨hBetaT2, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact add_le_one_of_le_one (haMem22 w hw l) (hBetaT2 w hw l)
    · rw [Pi.add_apply]
      exact add_le_one_of_le_one (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨haMem22, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact neg_le_one_of_le_one (haMem22 w hw l)
    · rw [Pi.neg_apply]
      exact neg_le_one_of_le_one (hao w hw k)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open scoped Classical

namespace InitialColumnsRealizeMinima

variable {F ι : Type} [Field F] {s : ℕ}

def extendByZero9 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem extend_by_zero_castLE (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    extendByZero9 j a (Fin.castLE j.is_le k) = a k := by
  simp [extendByZero9]

theorem extend_by_zero_injective (j : Fin (s + 1)) :
    Function.Injective (extendByZero9 (F := F) j) := by
  intro a b h
  funext k
  rw [← extend_by_zero_castLE j a k, ← extend_by_zero_castLE j b k, h]

theorem extend_by_zero_single (j : Fin (s + 1)) (k : Fin j) :
    extendByZero9 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [extendByZero9, h, Pi.single_apply, Fin.ext_iff]
  · have hNonzero : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [extendByZero9, h, hNonzero]

theorem initial_submatrix_mulVec (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ extendByZero9 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [extendByZero9, h]
  · intro k
    rw [extend_by_zero_castLE]

theorem initial_column_matrix_mulVec [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    initialColumnMatrix V C j *ᵥ a = V *ᵥ (C *ᵥ extendByZero9 j a) := by
  rw [initialColumnMatrix, initial_submatrix_mulVec, mulVec_mulVec]

theorem mul_initial_column_matrix_mulVec [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * initialColumnMatrix V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ extendByZero9 j a) := by
  rw [← mulVec_mulVec, initial_column_matrix_mulVec, mulVec_mulVec]

section KernelLocalData
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem mem_initial_admissible_vectors_iff (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ integralLattice2 (initialColumnMatrix V C j) Φ ↔
      C *ᵥ extendByZero9 j a ∈ integralLattice2 V Φ := by
  simp only [integralLattice2, Set.mem_ofPred_eq, mul_initial_column_matrix_mulVec]

theorem initial_column_archimedean_size (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    archimedeanSize (initialColumnMatrix V C j) a = archimedeanSize V (C *ᵥ extendByZero9 j a) := by
  simp only [archimedeanSize, initial_column_matrix_mulVec]

end KernelLocalData

def initialColumnLinearMap (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ extendByZero9 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [extendByZero9, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [extendByZero9, Pi.smul_apply]
    split_ifs <;> simp

theorem coe_initial_column_linear_map (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(initialColumnLinearMap C j) = fun a => C *ᵥ extendByZero9 j a :=
  rfl

theorem mulVec_extend_by_zero_single (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ extendByZero9 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [extend_by_zero_single, mulVec_single_one]
  rfl

theorem earlier_columns_subset_basis_image (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ extendByZero9 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ extendByZero9 j _ = _
  rw [mulVec_extend_by_zero_single]
  rfl

end InitialColumnsRealizeMinima

open InitialColumnsRealizeMinima in
theorem initial_columns_realize_minima : InitialColumnsRealizeMinima := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ extendByZero9 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (extend_by_zero_injective j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha hSpan => ?_⟩, fun k => ?_⟩
  · rw [initial_column_matrix_mulVec, initial_column_matrix_mulVec] at h
    exact hinj (hV.1 h)
  · rw [mem_initial_admissible_vectors_iff, mulVec_extend_by_zero_single]
    exact (hC.2 _).1
  · rw [mem_initial_admissible_vectors_iff] at ha
    rw [initial_column_archimedean_size, initial_column_archimedean_size, mulVec_extend_by_zero_single]
    refine (hC.2 _).2 _ ha fun hmem => hSpan ?_
    have h' := Submodule.span_mono (R := F) (earlier_columns_subset_basis_image C j k) hmem
    rw [← coe_initial_column_linear_map (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [initial_column_archimedean_size, mulVec_extend_by_zero_single]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open Matrix

namespace MaximalMinorRowExpansion

variable {L ι : Type} {n : ℕ}

theorem updateRow_submatrix_eq_submatrix (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramer_transpose_eq_updated_row_det [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, updateRow_submatrix_eq_submatrix]

theorem row_expansion_by_minor_ratios [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramer_transpose_eq_updated_row_det] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end MaximalMinorRowExpansion

theorem maximal_minor_row_expansion : MaximalMinorRowExpansion := by
  intro L ι _ _ _ w n M ⟨τ₀, hTauHalf⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have hDetAux4 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact hTauHalf (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, hDetAux4, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, MaximalMinorRowExpansion.row_expansion_by_minor_ratios M τ hDetAux4 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos hDetAux4)).mpr (hτ _)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open ArithmeticCore.Roth2.Subspace2 (mixedEmbeddingCoords mixed_coordinates_apply)
open scoped Classical

namespace MixedEmbeddingMatrixBound

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev MixedEmbeddingSpace : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def coordinates5 (x : MixedEmbeddingSpace F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def mixedCoordsEquiv : (index F × Fin n → ℝ) ≃ₗ[ℝ] MixedEmbeddingSpace F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := coordinates5 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [coordinates5]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [coordinates5]

variable {F n}

def blockMap2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    MixedEmbeddingSpace F n →ₗ[ℝ] MixedEmbeddingSpace F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem det_mixed_embedding_linear_map (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (blockMap2 G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [blockMap2, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def mixedEmbeddingMatrix (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((mixedCoordsEquiv F n).symm.toLinearMap ∘ₗ blockMap2 G ∘ₗ
    (mixedCoordsEquiv F n).toLinearMap)

theorem abs_det_mixed_embedding_matrix (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(mixedEmbeddingMatrix G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (blockMap2 G) (mixedCoordsEquiv F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [mixedEmbeddingMatrix, LinearMap.det_toMatrix', h, det_mixed_embedding_linear_map, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem mixed_coords_equiv_embedding (z : Fin n → F) :
    mixedCoordsEquiv F n (mixedEmbeddingCoords F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [mixedCoordsEquiv, mixed_coordinates_apply, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [mixedCoordsEquiv, mixed_coordinates_apply, mixedEmbedding_apply_isComplex]

theorem mixed_embedding_matrix_mulVec (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    mixedEmbeddingMatrix G *ᵥ mixedEmbeddingCoords F n z = coordinates5 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [mixedEmbeddingMatrix, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mixed_coords_equiv_embedding]
  change coordinates5 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [blockMap2, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [blockMap2, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end MixedEmbeddingMatrixBound

open MixedEmbeddingMatrixBound in
theorem mixed_embedding_matrix_bound : MixedEmbeddingMatrixBound := by
  intro F _ _ n G
  refine ⟨mixedEmbeddingMatrix G, (abs_det_mixed_embedding_matrix G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [mixed_embedding_matrix_mulVec] at h
    simp only [coordinates5] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [mixed_embedding_matrix_mulVec] at h0 h1
    simp only [coordinates5, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end ArithmeticCore.FixedDegree2

end
