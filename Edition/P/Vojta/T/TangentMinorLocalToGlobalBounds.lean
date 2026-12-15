/- Reading edition
Combines block matrix transformations, local determinant estimates, and the product
formula to bound a sum of logarithmic tangent minors over number field places.
-/

import P.Vojta.I.IndependentRowBasisCompletion
import P.Vojta.S.ScaledBlockMatrixDeterminants

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module Matrix ArithmeticCore.V.Vojta
open Fintype (card)

namespace TangentMinorPlaceSumAssembly

variable {F : Type} [Field F]

def appendSelectedRows {σ X κ : Type} {s r : ℕ} (A : Matrix (Fin s) (σ ⊕ X) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) :
    Matrix (Fin s ⊕ κ) σ F :=
  Matrix.of (Sum.elim (fun a => A.submatrix id Sum.inl a) fun c => Γ (g c))

def transformedTangentMatrix {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (y : κ → Fin s → F) : Matrix (Fin s ⊕ κ) X F :=
  (Matrix.fromBlocks 1 0 (Matrix.of fun c => y c ᵥ* D⁻¹) 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
    ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)

section importedIteratedJumpAckermannBound
variable {σ ι κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} (V : Matrix σ (σ ⊕ ι) F)
  (A : Matrix (Fin s) (σ ⊕ ι) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) (D : Matrix (Fin s) (Fin s) F)
  (y : κ → Fin s → F)

theorem transformed_tangent_row_inl (hA : A = A.submatrix id Sum.inl * V) (a : Fin s) :
    transformedTangentMatrix V (appendSelectedRows A Γ g) D y (.inl a) = (D * A) a := by
  have h : (appendSelectedRows A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  rw [transformedTangentMatrix, block_product_inl_row, h, ← hA]

theorem transformed_tangent_row_inr (hA : A = A.submatrix id Sum.inl * V) (hD : D.det ≠ 0) (c : κ) :
    transformedTangentMatrix V (appendSelectedRows A Γ g) D y (.inr c) = (Γ * V) (g c) + y c ᵥ* A := by
  have h : (appendSelectedRows A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  have h2 : (appendSelectedRows A Γ g * V) (.inr c) = (Γ * V) (g c) := by
    ext l
    simp [appendSelectedRows, Matrix.mul_apply]
  rw [transformedTangentMatrix, block_product_inr_row, h, ← hA, h2]
  show (Γ * V) (g c) + (y c ᵥ* D⁻¹) ᵥ* (D * A) = _
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD.isUnit, Matrix.one_mul]

end importedIteratedJumpAckermannBound

theorem sigma_matrix_entries_of_sum_rows {σ X κ : Type} {s : ℕ} (x : X → F) (R : Matrix (Fin s ⊕ κ) X F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) (P : Fin s ⊕ κ → F → Prop)
    (h1 : ∀ a t, P (.inl a) (R (.inl a) (I t) / x (I t))) (h2 : ∀ c t, P (.inr c) (R (.inr c) (I t) / x (I t))) :
    ∀ i t, P (e i) ((sigmaMatrices x R I).submatrix e id i t) := by
  intro i t
  show P (e i) (R (e i) (I t) / x (I t))
  generalize e i = j
  rcases j with a | c
  exacts [h1 a t, h2 c t]

theorem row_independent_of_product_minor {σ X : Type} [Fintype σ] {s : ℕ} (V : Matrix σ X F) (A₀ : Matrix (Fin s) σ F)
    (B : Fin s → X) (hB : ((A₀ * V).submatrix id B).det ≠ 0) : LinearIndependent F fun a => A₀ a := by
  have h1 : LinearIndependent F fun a => (A₀ * V).submatrix id B a :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hB.isUnit)
  refine LinearIndependent.of_comp ((LinearMap.funLeft F F B).comp (Matrix.vecMulLinear V)) ?_
  convert h1 using 1
  funext a j
  simp [Matrix.vecMulLinear, LinearMap.funLeft, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem exists_add_vec_mul_eq_zero_on_minor {X : Type} {s : ℕ} (A : Matrix (Fin s) X F) (B : Fin s → X)
    (hB : (A.submatrix id B).det ≠ 0) (ν : X → F) : ∃ y : Fin s → F, ∀ j, (ν + y ᵥ* A) (B j) = 0 := by
  refine ⟨-((ν ∘ B) ᵥ* (A.submatrix id B)⁻¹), fun j => ?_⟩
  have h : (ν ∘ B) ᵥ* (A.submatrix id B)⁻¹ ᵥ* A.submatrix id B = ν ∘ B := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB.isUnit, Matrix.vecMul_one]
  have h2 : ∀ z : Fin s → F, (z ᵥ* A) (B j) = (z ᵥ* A.submatrix id B) j := fun z => by
    simp [Matrix.vecMul, dotProduct]
  rw [Pi.add_apply, h2, Matrix.neg_vecMul, h]
  simp

theorem coord_ne_zero_of_tangent_log_minor_ne_zero {σ X : Type} [Fintype σ] [DecidableEq σ] {x : X → F} {V : Matrix σ X F} {I : σ → X}
    (h : tangentLogMinor x V I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold tangentLogMinor
  exact Matrix.det_eq_zero_of_column_eq_zero t fun i => by simp [h0]

variable [NumberField F]

theorem log_product_formula_of_finite_support (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hPsiInfinitePos : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hProductFormula := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hProductFormula
  have h := congrArg Real.log hProductFormula
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hPsiInfinitePos v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hPsiInfinitePos v) _).ne'

theorem finite_place_log_det_le (w : FinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (R : ι → ℝ)
    (hR : ∀ i, 0 < R i) (h : ∀ i j, w (M i j) ≤ R i) (hM : M.det ≠ 0) :
    Real.log (w M.det) ≤ ∑ i, Real.log (R i) := by
  have h1 : w M.det ≤ ∏ i, R i :=
    nonarchimedean_det_le_prod2 w.1 (fun x y => FinitePlace.add_le w x y) M R h
  rw [← Real.log_prod (fun i _ => (hR i).ne')]
  exact Real.log_le_log (FinitePlace.pos_iff.mpr hM) h1

omit [NumberField F] in
theorem infinite_place_log_det_le (v : InfinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (K : ℝ)
    (h : ∀ i j, v (M i j) ≤ Real.exp K) (hM : M.det ≠ 0) :
    Real.log (v M.det) ≤ Real.log (card ι).factorial + card ι * K := by
  have h1 : v M.det ≤ (card ι).factorial • Real.exp K ^ card ι := Matrix.det_le (abv := v.1) h
  rw [nsmul_eq_mul] at h1
  have hf : (0 : ℝ) < (card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 := Real.log_le_log (InfinitePlace.pos_iff.mpr hM) h1
  rwa [Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_exp] at h2

theorem finite_place_le_of_mul_le (w : FinitePlace F) {c z : F} {R : ℝ} (hc : c ≠ 0) (h : w (c * z) ≤ R) :
    w z ≤ (w c)⁻¹ * R := by
  have hc' : 0 < w c := FinitePlace.pos_iff.mpr hc
  rw [map_mul] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc', mul_comm]
  exact h


omit [NumberField F] in
theorem sum_optional_indicator_le {s : ℕ} (a₀ : Option (Fin s)) {L : ℝ} (hL : 0 ≤ L) :
    ∑ a : Fin s, (if some a = a₀ then L else 0) ≤ L := by
  rcases a₀ with _ | a₁
  · simpa using hL
  · rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb]) (by simp)]
    simp

section slot_optional_label_card_le
variable {σ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} {x : σ ⊕ ι → F}
  {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Γ : Matrix (Fin r) σ F} {g : κ → Fin r}
  {e : σ ≃ Fin s ⊕ κ} {C : Matrix (Fin s) (Fin s) F}

omit [NumberField F] in
theorem infinite_place_tangent_minor_le (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((appendSelectedRows A Γ g).submatrix e id).det ≠ 0) (v : InfinitePlace F) {Λ Λ' : ℝ} (hΛ : 0 ≤ Λ)
    (hLamNonneg5 : 0 ≤ Λ') (hDataZ : ∀ a l, v ((C * A) a l / x l) ≤ Real.exp Λ')
    (hCoordBound16 : PivotRatioProperty x A (Γ * V) fun t => v t ≤ Real.exp Λ) {I : σ → σ ⊕ ι} (hI : tangentLogMinor x V I ≠ 0) :
    Real.log (v (tangentLogMinor x V I)) + Real.log (v (C.det * ((appendSelectedRows A Γ g).submatrix e id).det)) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') := by
  obtain ⟨B, hB, hCoordBound16⟩ := hCoordBound16
  choose y hy using fun c => exists_add_vec_mul_eq_zero_on_minor A B hB ((Γ * V) (g c))
  have hM := det_scaled_block_product x V (appendSelectedRows A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) C y) I).submatrix e id).det = _ at hM
  have hb : ∀ i t, v ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) C y) I).submatrix e id i t) ≤ Real.exp (Λ + Λ') := by
    refine fun i t => sigma_matrix_entries_of_sum_rows x _ e I (fun _ z => v z ≤ Real.exp (Λ + Λ')) (fun a t => ?_) (fun c t => ?_) i t
    · rw [transformed_tangent_row_inl V A Γ g C y hA]
      exact (hDataZ a (I t)).trans (Real.exp_le_exp.mpr (by linarith))
    · rw [transformed_tangent_row_inr V A Γ g C y hA hC]
      exact (hCoordBound16 (g c) (y c) (hy c) (I t)).trans (Real.exp_le_exp.mpr (by linarith))
  have hNonzero : ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := infinite_place_log_det_le v _ (Λ + Λ') hb hNonzero
  rw [hM, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (InfinitePlace.pos_iff.mpr hI).ne'] at h
  linarith

theorem finite_place_tangent_minor_le (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((appendSelectedRows A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {N : ℕ} (hN : (N : F) ≠ 0) {m : F}
    (hm : m ≠ 0) (hDataZ : ∀ a l, w (N * ((C * A) a l / x l)) ≤ 1) (hCoordBound16 : PivotRatioProperty x A (Γ * V) fun t => w (m * t) ≤ 1)
    {I : σ → σ ⊕ ι} (hI : tangentLogMinor x V I ≠ 0) :
    Real.log (w (tangentLogMinor x V I)) + Real.log (w (C.det * ((appendSelectedRows A Γ g).submatrix e id).det)) ≤
      -(s * Real.log (w (N : F))) - card κ * Real.log (w m) := by
  obtain ⟨B, hB, hCoordBound16⟩ := hCoordBound16
  choose y hy using fun c => exists_add_vec_mul_eq_zero_on_minor A B hB ((Γ * V) (g c))
  have hM := det_scaled_block_product x V (appendSelectedRows A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) C y) I).submatrix e id).det = _ at hM
  have hN' : 0 < w (N : F) := FinitePlace.pos_iff.mpr hN
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have hb : ∀ i t, w ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) C y) I).submatrix e id i t) ≤
      Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => sigma_matrix_entries_of_sum_rows x _ e I (fun j z => w z ≤ Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [transformed_tangent_row_inl V A Γ g C y hA]
      exact (finite_place_le_of_mul_le w hN (hDataZ a (I t))).trans_eq (mul_one _)
    · simp only [Sum.elim_inr]
      rw [transformed_tangent_row_inr V A Γ g C y hA hC]
      exact (finite_place_le_of_mul_le w hm (hCoordBound16 (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have hNonzero : ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := finite_place_log_det_le w _ _ (fun i => by rcases e i with a | c <;> simp [hN', hm']) hb hNonzero
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [hM, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (FinitePlace.pos_iff.mpr hI).ne'] at h
  linarith

theorem adjusted_finite_place_minor_le (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((appendSelectedRows A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {m : F} (hm : m ≠ 0)
    (hCoordBound16 : PivotRatioProperty x A (Γ * V) fun t => w (m * t) ≤ 1) {q : ℕ} (hq : (q : F) ≠ 0) {normBase logBound12 : ℝ} (hOneLeBase6 : 1 ≤ normBase)
    (hLogInvEq : Real.log (w (q : F))⁻¹ = logBound12) (hLogNormLe5 : Real.log normBase ≤ logBound12) (hlt : ∀ z : F, w z < 1 → w z ≤ normBase⁻¹)
    {U : Matrix (Fin s) (Fin s) F} {a₀ : Option (Fin s)} (hU : w U.det = 1)
    (hb : ∀ a l, (some a ≠ a₀ → w ((U * (C * A)) a l / x l) ≤ 1) ∧ w (q * ((U * (C * A)) a l / x l)) ≤ 1 ∧
      (w (x l) = 1 → w (q * ((U * (C * A)) a l / x l)) < 1))
    {I : σ → σ ⊕ ι} (hI : tangentLogMinor x V I ≠ 0) :
    Real.log (w (tangentLogMinor x V I)) + Real.log (w (C.det * ((appendSelectedRows A Γ g).submatrix e id).det)) -
      (if ∃ t, w (x (I t)) ≠ 1 then Real.log normBase else 0) ≤ -(card κ * Real.log (w m)) + (logBound12 - Real.log normBase) := by
  obtain ⟨B, hB, hCoordBound16⟩ := hCoordBound16
  choose y hy using fun c => exists_add_vec_mul_eq_zero_on_minor A B hB ((Γ * V) (g c))
  have hUDetNe : U.det ≠ 0 := fun h => by simp [h] at hU
  have hProdDetNe : (U * C).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hUDetNe hC
  have hM := det_scaled_block_product x V (appendSelectedRows A Γ g) (U * C) (Matrix.of fun c => y c ᵥ* (U * C)⁻¹) e I
  change ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) (U * C) y) I).submatrix e id).det = _ at hM
  have hq' : 0 < w (q : F) := FinitePlace.pos_iff.mpr hq
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have hConstantPos3 : 0 < normBase := by linarith
  have hb' : ∀ i t, w ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) (U * C) y) I).submatrix e id i t) ≤
      Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then normBase⁻¹ else 1) else 1)
        (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => sigma_matrix_entries_of_sum_rows x _ e I (fun j z => w z ≤ Sum.elim (fun a => if some a = a₀ then
      (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then normBase⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [transformed_tangent_row_inl V A Γ g (U * C) y hA, Matrix.mul_assoc]
      obtain ⟨h1, h2, h3⟩ := hb a (I t)
      split_ifs with ha hu
      · exact finite_place_le_of_mul_le w hq (hlt _ (h3 (hu t)))
      · exact (finite_place_le_of_mul_le w hq h2)
      · exact h1 ha
    · simp only [Sum.elim_inr]
      rw [transformed_tangent_row_inr V A Γ g (U * C) y hA hProdDetNe]
      exact (finite_place_le_of_mul_le w hm (hCoordBound16 (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have hNonzero : ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) (U * C) y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hProdDetNe hT) hI
  have hpos : ∀ i, 0 < Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then normBase⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) (e i) := by
    intro i
    rcases e i with a | c
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simpa using hm'
  have h := finite_place_log_det_le w _ _ hpos hb' hNonzero
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then normBase⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hw : w ((sigmaMatrices x (transformedTangentMatrix V (appendSelectedRows A Γ g) (U * C) y) I).submatrix e id).det =
      w (C.det * ((appendSelectedRows A Γ g).submatrix e id).det) * w (tangentLogMinor x V I) := by
    rw [hM, Matrix.det_mul]
    simp only [map_mul, hU, one_mul]
  rw [hw, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne' (FinitePlace.pos_iff.mpr hI).ne'] at h
  have hLogNonneg : 0 ≤ Real.log normBase := Real.log_nonneg hOneLeBase6
  have hLogWeight : ∀ a : Fin s, Real.log (if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then normBase⁻¹ else 1) else 1) = if some a = a₀ then
        logBound12 + (if ∀ t, w (x (I t)) = 1 then -Real.log normBase else 0) else 0 := by
    intro a
    split_ifs with ha hu
    · rw [Real.log_mul (inv_pos.mpr hq').ne' (inv_pos.mpr hConstantPos3).ne', hLogInvEq, Real.log_inv]
    · rw [mul_one, hLogInvEq, add_zero]
    · exact Real.log_one
  simp only [hLogWeight] at h
  by_cases hu : ∀ t, w (x (I t)) = 1
  · have hs := sum_optional_indicator_le a₀ (L := logBound12 + -Real.log normBase) (by linarith)
    simp only [hu, implies_true, ↓reduceIte] at h hs
    have hExistsNonunit : ¬ ∃ t, w (x (I t)) ≠ 1 := fun ⟨t, ht⟩ => ht (hu t)
    simp only [hExistsNonunit, ↓reduceIte]
    linarith
  · have hs := sum_optional_indicator_le a₀ (L := logBound12 + 0) (by linarith)
    simp only [hu, ↓reduceIte] at h hs
    have hExistsNonunit : ∃ t, w (x (I t)) ≠ 1 := by
      by_contra h'
      push Not at h'
      exact hu h'
    simp only [hExistsNonunit, ↓reduceIte]
    linarith

end slot_optional_label_card_le

end TangentMinorPlaceSumAssembly

open TangentMinorPlaceSumAssembly in
theorem assemble_tangent_minor_place_sum : TangentMinorPlaceSumAssembly := by
  intro slot_optional_label_card_le F σ ι _ _ _ _ _ s N Λ Λ' x V A C hN hΛ hLamNonneg5 hA hC hcomp hSpec a b ha hb
  obtain ⟨r, Γ, m, hRank, hm0, hGamma, hmBound, exists_bound3⟩ := hcomp
  obtain ⟨hUpperLeft, hRight⟩ := hSpec
  obtain ⟨primeOf, hPrimeSpec, hw, hD⟩ := slot_optional_label_card_le F
  have hli : LinearIndependent F fun a => A.submatrix id Sum.inl a := by
    obtain ⟨B, hB, -⟩ := exists_bound3 (Classical.arbitrary _)
    rw [hA] at hB
    exact row_independent_of_product_minor V _ B hB
  obtain ⟨κ, _, _, g, e, hT⟩ := exists_strict_preserving_rel (A.submatrix id Sum.inl) Γ hli hRank
  change ((appendSelectedRows A Γ g).submatrix e id).det ≠ 0 at hT
  obtain ⟨ψ, hPsiDef⟩ : ∃ ψ, ψ = C.det * ((appendSelectedRows A Γ g).submatrix e id).det := ⟨_, rfl⟩
  have hψ : ψ ≠ 0 := hPsiDef ▸ mul_ne_zero hC hT
  have hm : (m : F) ≠ 0 := by simpa using hm0
  have hNNe : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hcard : (card σ : ℝ) = s + card κ := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hfin : ((Function.mulSupport fun w : FinitePlace F => w ψ) ∪
      (Function.mulSupport fun w : FinitePlace F => w (N : F)) ∪
      (Function.mulSupport fun w : FinitePlace F => w (m : F)) ∪
      ⋃ I : {I : σ → σ ⊕ ι // tangentLogMinor x V I ≠ 0},
        ((Function.mulSupport fun w : FinitePlace F => w (tangentLogMinor x V I.1)) ∪
          ⋃ t, Function.mulSupport fun w : FinitePlace F => w (x (I.1 t)))).Finite :=
    (((FinitePlace.hasFiniteMulSupport hψ).union (FinitePlace.hasFiniteMulSupport hNNe)).union
      (FinitePlace.hasFiniteMulSupport hm)).union (Set.finite_iUnion fun I =>
        (FinitePlace.hasFiniteMulSupport I.2).union
          (Set.finite_iUnion fun t => FinitePlace.hasFiniteMulSupport (coord_ne_zero_of_tangent_log_minor_ne_zero I.2 t)))
  have hout : ∀ w, w ∉ hfin.toFinset → w ψ = 1 ∧ w (N : F) = 1 ∧ w (m : F) = 1 ∧
      ∀ I, tangentLogMinor x V I ≠ 0 → w (tangentLogMinor x V I) = 1 ∧ ∀ t, w (x (I t)) = 1 := by
    intro w hw'
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw'
    exact ⟨hw'.1.1.1, hw'.1.1.2, hw'.1.2, fun I hI => ⟨(hw'.2 ⟨I, hI⟩).1, (hw'.2 ⟨I, hI⟩).2⟩⟩
  unfold ArithmeticCore.V.placeLogSum
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw'
    by_contra hwAux4
    obtain ⟨-, -, -, hj⟩ := hout w hwAux4
    apply hw'
    obtain ⟨h1, h2⟩ := hj (b w) (hb w)
    simp [h1, h2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (tangentLogMinor x V (a v))) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ) := by
    intro v
    have h := infinite_place_tangent_minor_le hA hC hT v hΛ hLamNonneg5 (hUpperLeft v) (exists_bound3 v) (ha v)
    rw [← hPsiDef] at h
    linarith
  have hLogFinite : ∀ w : FinitePlace F, Real.log (w (tangentLogMinor x V (b w))) -
      (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      -Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
        (if w (N : F) = 1 then hPrimeSpec w * Real.log (primeOf w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
          else 0) := by
    intro w
    obtain ⟨hnpos, hPrime, hnorm, hlt⟩ := hw w
    have hOneLeNorm : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact w.maximalIdeal.ne_bot
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    by_cases hPlaceFinite : w (N : F) = 1
    · have := Fact.mk (primeOf w).2
      have hq : ((primeOf w : ℕ) : F) ≠ 0 := by exact_mod_cast (primeOf w).2.ne_zero
      have hwq : w ((primeOf w : ℕ) : F) = (((primeOf w : ℕ) : ℝ)⁻¹) ^ hPrimeSpec w := by
        have h := hPrime ((primeOf w : ℕ) : ℚ)
        rw [Rat.cast_natCast] at h
        rw [h, padicNorm.padicNorm_p_of_prime]
        push_cast
        rfl
      have hPrimeGt : (1 : ℝ) < ((primeOf w : ℕ) : ℝ) := by exact_mod_cast (primeOf w).2.one_lt
      have hPlaceLt : w ((primeOf w : ℕ) : F) < 1 := by
        rw [hwq]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hPrimeGt) hnpos.ne'
      obtain ⟨U, a₀, hU, haZero⟩ := (hRight w).2 hPlaceFinite (primeOf w) (primeOf w).2 hPlaceLt
      have hLogInvEq : Real.log (w ((primeOf w : ℕ) : F))⁻¹ = hPrimeSpec w * Real.log (primeOf w : ℕ) := by
        rw [hwq, ← inv_pow, inv_inv, Real.log_pow]
      have hLogNormLe5 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ hPrimeSpec w * Real.log (primeOf w : ℕ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by linarith) (by exact_mod_cast hnorm)
      have h := adjusted_finite_place_minor_le hA hC hT w hm (hmBound w) hq hOneLeNorm hLogInvEq hLogNormLe5 hlt hU haZero (hb w)
      rw [← hPsiDef] at h
      simp only [hPlaceFinite, ↓reduceIte, Real.log_one]
      linarith
    · have h := finite_place_tangent_minor_le hA hC hT w hNNe hm ((hRight w).1 hPlaceFinite) (hmBound w) (hb w)
      rw [← hPsiDef] at h
      have hExistsNonunit : 0 ≤ (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact Real.log_nonneg hOneLeNorm
        · exact le_rfl
      simp only [hPlaceFinite, ↓reduceIte]
      linarith
  set S := hfin.toFinset
  have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hProdPsi := log_product_formula_of_finite_support ψ hψ S fun w hw' => (hout w hw').1
  have hProdN := log_product_formula_of_finite_support (N : F) hNNe S fun w hw' => (hout w hw').2.1
  have hProdM := log_product_formula_of_finite_support (m : F) hm S fun w hw' => (hout w hw').2.2.1
  simp only [InfinitePlace.map_natCast] at hProdN
  rw [← Finset.sum_mul, hMultSum] at hProdN
  have hInfSumLe : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) ≤ finrank ℚ F * Λ := by
    rw [← hMultSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : v (m : F) ≤ max 1 (house (m : F)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_embedding_le_house _ _
    exact (Real.log_le_log (InfinitePlace.pos_iff.mpr hm) h1).trans hGamma
  have hFilter := hD (S.filter fun w => w (N : F) = 1)
  rw [Finset.sum_filter] at hFilter
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (tangentLogMinor x V (a v))) ≤
      finrank ℚ F * (Real.log (card σ).factorial + card σ * (Λ + Λ')) -
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMultSum]
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ S) => hLogFinite w
  have h3 : ∑ w ∈ S, (-Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
      (if w (N : F) = 1 then hPrimeSpec w * Real.log (primeOf w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        else 0)) = -∑ w ∈ S, Real.log (w ψ) - s * ∑ w ∈ S, Real.log (w (N : F)) -
      card κ * ∑ w ∈ S, Real.log (w (m : F)) + ∑ w ∈ S, (if w (N : F) = 1 then
        hPrimeSpec w * Real.log (primeOf w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hLogFact : Real.log (card σ).factorial ≤ card σ * card σ := by
    rcases Nat.eq_zero_or_pos (card σ) with h0 | hpos
    · simp [h0]
    · have hle : ((card σ).factorial : ℝ) ≤ (card σ : ℝ) ^ card σ := by
        exact_mod_cast Nat.factorial_le_pow (card σ)
      calc Real.log (card σ).factorial ≤ Real.log ((card σ : ℝ) ^ card σ) :=
            Real.log_le_log (by positivity) hle
        _ = card σ * Real.log (card σ) := Real.log_pow _ _
        _ ≤ card σ * card σ := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (Nat.cast_nonneg _)
  have hsN : (s : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(s * (finrank ℚ F * Real.log N)) := by
    rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
    ring
  have hKappaSum : (card κ : ℝ) * ∑ w ∈ S, Real.log (w (m : F)) ≥ -(card κ * (finrank ℚ F * Λ)) := by
    rw [show ∑ w ∈ S, Real.log (w (m : F)) = -∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) by
      linarith]
    nlinarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hs : (s : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hk : (card κ : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have e1 : (finrank ℚ F : ℝ) * Real.log (card σ).factorial ≤ finrank ℚ F * (card σ * card σ) :=
    mul_le_mul_of_nonneg_left hLogFact hd
  have e2 : (s : ℝ) * (finrank ℚ F * Real.log N) ≤ card σ * (finrank ℚ F * Real.log N) :=
    mul_le_mul_of_nonneg_right hs (mul_nonneg hd hLogNNonneg)
  have hKappaLe : (card κ : ℝ) * (finrank ℚ F * Λ) ≤ card σ * (finrank ℚ F * Λ) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hd hΛ)
  have h4 := add_le_add h1 (h2.trans_eq h3)
  refine le_trans (le_of_eq ?_) (h4.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · linarith

end ArithmeticCore.V.AtlasAssembly
