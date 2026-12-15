/- Reading edition
Chooses a maximal independent column set of an integer matrix and uses Gram determinants
and adjugates to build kernel vectors with Hadamard-type bounds spanning all kernels after
inverting the determinant.
-/

module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace ArithmeticCore.Specialization12.BoundedIntegerKernel2

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def extendByZero7 (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem extend_by_zero_apply_mem (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : extendByZero7 S y c = y c := by
  simp [extendByZero7]

omit [Fintype C] in
theorem extend_apply_of_not_mem (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    extendByZero7 S y c = 0 := by
  simp [extendByZero7, hc]

def columnSubmatrix {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem mulVec_extend {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ extendByZero7 S y = columnSubmatrix M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, columnSubmatrix, submatrix_apply, id]
  calc ∑ c, M r c * extendByZero7 S y c = ∑ c ∈ S, M r c * extendByZero7 S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [extend_apply_of_not_mem S y hc]).symm
    _ = ∑ c : S, M r c * extendByZero7 S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [extend_by_zero_apply_mem]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem exists_maximal_indep (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have hNonzero : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card hNonzero
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem exists_smul_column_eq_of_not_indep_insert {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = columnSubmatrix M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, hMEstimate, hNonzero⟩ := hj
  set a' := Function.update a j 0 with haPrimeDef
  have ha' : ∀ c ∉ S, a' c = 0 := by
    intro c hc
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp only [a', Function.update_of_ne hcj]
      exact ha c (by simp [hcj, hc])
  have hsplit : a = a j • Pi.single j 1 + a' := by
    funext c
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp [a', hcj]
  refine ⟨a j, fun h0 => hNonzero ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at hMEstimate ⊢
    exact hS a' ha' hMEstimate
  · have hExtend15 : extendByZero7 S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [extendByZero7, hc]
      · simp [extendByZero7, hc, ha' c hc]
    rw [← mulVec_extend, hExtend15, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, hMEstimate]

omit [Fintype R] [Fintype C] in
theorem extend_single (S : Finset C) {j : C} (hj : j ∈ S) :
    extendByZero7 S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [extendByZero7, hc]
    · simp [extendByZero7, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [extendByZero7, hc, hcj]

omit [Fintype R] in
theorem exists_column_relation {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = columnSubmatrix M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← mulVec_extend, extend_single S hj]
  · exact exists_smul_column_eq_of_not_indep_insert hS (hmax j hj)

def gramMatrix2 (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (columnSubmatrix M S)ᵀ * columnSubmatrix M S

theorem det_gram_matrix_ne_zero {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (gramMatrix2 M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, hSmooth2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have hPy : columnSubmatrix M S *ᵥ y = 0 := by
    have h2 : (columnSubmatrix M S *ᵥ y) ⬝ᵥ (columnSubmatrix M S *ᵥ y) = 0 := by
      calc (columnSubmatrix M S *ᵥ y) ⬝ᵥ (columnSubmatrix M S *ᵥ y) = y ⬝ᵥ ((columnSubmatrix M S)ᵀ *ᵥ (columnSubmatrix M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (columnSubmatrix M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (gramMatrix2 M S *ᵥ y) := by rw [gramMatrix2, mulVec_mulVec]
        _ = 0 := by rw [hSmooth2, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (extendByZero7 S y) (fun c hc => extend_apply_of_not_mem S y hc)
    (by rw [mulVec_extend]; exact hPy)
  funext c
  simpa [extend_by_zero_apply_mem] using congrFun h3 c

def gramKernelVector (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (gramMatrix2 M S).det • Pi.single j 1 -
    extendByZero7 S ((gramMatrix2 M S).adjugate *ᵥ ((columnSubmatrix M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem mulVec_cramer_solution_eq_zero {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = columnSubmatrix M S *ᵥ w) : M *ᵥ gramKernelVector M S j = 0 := by
  have h : e • (M *ᵥ gramKernelVector M S j) = 0 := by
    calc e • (M *ᵥ gramKernelVector M S j)
        = (gramMatrix2 M S).det • (e • (M *ᵥ Pi.single j 1)) - columnSubmatrix M S *ᵥ ((gramMatrix2 M S).adjugate *ᵥ
            ((columnSubmatrix M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [gramKernelVector, mulVec_sub, mulVec_smul, mulVec_extend, smul_sub]
          rw [smul_comm]
      _ = (gramMatrix2 M S).det • (columnSubmatrix M S *ᵥ w) - columnSubmatrix M S *ᵥ (((gramMatrix2 M S).adjugate * gramMatrix2 M S) *ᵥ
          w) := by
          rw [hw, gramMatrix2, mulVec_mulVec w (columnSubmatrix M S)ᵀ (columnSubmatrix M S),
            mulVec_mulVec w ((columnSubmatrix M S)ᵀ * columnSubmatrix M S).adjugate ((columnSubmatrix M S)ᵀ * columnSubmatrix M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem exists_sum_gram_kernel_vectors {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((gramMatrix2 M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (gramKernelVector M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (gramMatrix2 M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (gramKernelVector M S j c : Λ) with hyDef2
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have hCramer5 : ∀ j, (gramKernelVector M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [gramKernelVector, Pi.sub_apply, Pi.smul_apply, extend_apply_of_not_mem _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [hyDef2, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hCramer5, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have hMulVecY : M.map f *ᵥ y = 0 := by
    have hWitness : ∀ j, M.map f *ᵥ (fun c => (gramKernelVector M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (gramKernelVector M S j) r
      obtain ⟨e, he, w, hw⟩ := exists_column_relation hS hmax j
      rw [mulVec_cramer_solution_eq_zero he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [hyDef2, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, hWitness]
  have hyS : y = extendByZero7 S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [extendByZero7, hc]
    · rw [hoff c hc, extend_apply_of_not_mem _ _ hc]
  have hP : columnSubmatrix (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← mulVec_extend, ← hyS, hMulVecY]
  have hG : (gramMatrix2 M S).map f = (columnSubmatrix (M.map f) S)ᵀ * columnSubmatrix (M.map f) S := by
    rw [gramMatrix2, Matrix.map_mul, transpose_map]; rfl
  have hDet23 : ((gramMatrix2 M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((gramMatrix2 M S).map f).adjugate *ᵥ (((gramMatrix2 M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, hDet23, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [extendByZero7]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (gramKernelVector M S j c : Λ) := by
    rw [← sub_eq_zero, ← hyDef2]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem abs_sum_mul_le_card_mul3 {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem abs_gram_det_and_cramer_le {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(gramMatrix2 M S).det| ≤ bound R C H ∧ ∀ j c, |gramKernelVector M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have hYBound : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have hEstimate2 : ∀ i j, |gramMatrix2 M S i j| ≤ Y := by
    intro i j
    have := abs_sum_mul_le_card_mul3 (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [gramMatrix2, mul_apply, transpose_apply, columnSubmatrix, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have hNonneg : 0 ≤ A := by positivity
  have hDet23 : |(gramMatrix2 M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) hEstimate2
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(gramMatrix2 M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(gramMatrix2 M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact hEstimate2 a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((columnSubmatrix M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := abs_sum_mul_le_card_mul3 (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, columnSubmatrix, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((gramMatrix2 M S).adjugate *ᵥ ((columnSubmatrix M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using abs_sum_mul_le_card_mul3 _ _ (fun k => hadj c k) (fun k => hq j k)
  have hExtend15 : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |extendByZero7 S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [extendByZero7, hc] using hy ⟨c, hc⟩
    · rw [extend_apply_of_not_mem _ _ hc, abs_zero]; positivity
  have hCramer5 : ∀ j c, |gramKernelVector M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [gramKernelVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(gramMatrix2 M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((gramMatrix2 M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (hExtend15 _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have hAux : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg hNonneg (sub_nonneg.mpr hYBound)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ hYBound (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨hDet23.trans (by linarith), fun j c => (hCramer5 j c).trans hAux⟩

omit [DecidableEq C] in
theorem exists_bounded_kernel_spanning_set (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_maximal_indep M
  obtain ⟨hd, hWitness⟩ := abs_gram_det_and_cramer_le hM S
  refine ⟨(gramMatrix2 M S).det, gramKernelVector M S, det_gram_matrix_ne_zero hS, hd, hWitness, fun j => ?_,
    fun Λ _ hu x hx => exists_sum_gram_kernel_vectors hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := exists_column_relation hS hmax j
  exact mulVec_cramer_solution_eq_zero he hw


end ArithmeticCore.Specialization12.BoundedIntegerKernel2
