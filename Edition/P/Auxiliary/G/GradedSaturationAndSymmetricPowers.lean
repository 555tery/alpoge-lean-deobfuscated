/- Reading edition
Expresses graded saturation as a directed supremum for shift-stable families and proves
that invertible symmetric power transformations preserve saturation under images and
preimages.
-/

module

public import P.Auxiliary.P.PolynomialMatricesAndSaturation
public import P.Auxiliary.C.CoprimeShiftMatrixLeftInverse

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace GradedSaturation
open SubmoduleModel.Sub FiniteRankModel PolynomialTruncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem comap_iSup_of_directed (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    comap2 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).comap2 t : M.Sub ι) := by
  refine CompleteValuedLattice.map_iSup_directed (L := M.Sub κ) (L' := M.Sub ι) (f := comap2 t) (fun _ _ => comap_mono2 t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, val_eq_dim, val_eq_dim, val_eq_dim, val_eq_dim, ← rel_toReal_eq_dim_sub hxy,
    ← rel_toReal_eq_dim_sub (comap_mono2 t hxy)]
  exact ENNReal.toReal_mono (rel_ne_top _ _) (M.rel_comap_le t x y)

theorem dim_iSup_le_of_directed {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, size2 (A j) ≤ c) :
    size2 (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteValuedLattice.isLUB_val_iSup (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive IsLinearProduct : K[X] → ℕ → Prop
  | one : IsLinearProduct 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : IsLinearProduct q m → IsLinearProduct ((C α * X + C β) * q) (m + 1)

theorem IsLinearProduct.natDegree_le2 {q : K[X]} {m : ℕ} (h : IsLinearProduct q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (natDegree_linear_le_one _ _) ih).trans_eq (add_comm _ _))

theorem IsLinearProduct.mul {q q' : K[X]} {m m' : ℕ} (h : IsLinearProduct q m) (h' : IsLinearProduct q' m') :
    IsLinearProduct (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem is_linear_product_finset_prod {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    IsLinearProduct (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using IsLinearProduct.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem IsLinearProduct.exists_factorization {q : K[X]} {m : ℕ} (h : IsLinearProduct q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section CompatibleExtension
variable {a : StructuralData M}

abbrev LinearProductIndex (K : Type) [Field K] := {x : K[X] × ℕ // IsLinearProduct x.1 x.2}

instance : Nonempty (LinearProductIndex K) := ⟨⟨(1, 0), .one⟩⟩

def final_consequence (a : StructuralData M) (e : ℕ) (x : LinearProductIndex K) : M.Sub (Fin e) :=
    (a (e + x.1.2)).comap2 (multMatrix x.1.1 e (e + x.1.2))

theorem saturation_eq_iSup_comap (a : StructuralData M) (e : ℕ) : a.saturation2 e = ⨆ x, final_consequence a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (final_consequence a e) ⟨(_, m), is_linear_product_finset_prod l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.exists_factorization
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [final_consequence, hx]))

theorem comap_linear_product_le_saturation {q : K[X]} {m e e' : ℕ} (h : IsLinearProduct q m) (he : e' = e + m) :
    (a e').comap2 (multMatrix q e e') ≤ a.saturation2 e := by
  subst he
  exact saturation_eq_iSup_comap a e ▸ le_iSup (final_consequence a e) ⟨(q, m), h⟩

theorem le_saturation (a : StructuralData M) (e : ℕ) : a e ≤ a.saturation2 e := by
  simpa [mulMatrix_one] using comap_linear_product_le_saturation (a := a) (e := e) (e' := e) IsLinearProduct.one rfl

theorem comap_le_comap_mul (h : a.IsShiftStable) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').comap2 (multMatrix q e e') ≤ (a e'').comap2 (multMatrix (q' * q) e e'') := by
  rw [← mulMatrix_mul_mulMatrix q' hq, ← comap_comap2]
  exact comap_mono2 _ (map_le_iff_le_comap2.1 (map_poly_le_of_stable h fun j hj => by omega))

theorem directed_saturation_terms (h : a.IsShiftStable) (e : ℕ) : Directed (· ≤ ·) (final_consequence a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.natDegree_le2
  have d' := hq'.natDegree_le2
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, comap_le_comap_mul h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [final_consequence, mul_comm q' q] at *
    exact comap_le_comap_mul h (by omega) (by omega)

theorem saturation_isSaturated (h : a.IsShiftStable) : a.saturation2.IsSaturated2 := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := natDegree_linear_le_one α β
    omega
  have lin : IsLinearProduct (C α * X + C β) 1 := by simpa using IsLinearProduct.one.cons h₀
  rw [saturation_eq_iSup_comap a (e + 1), comap_iSup_of_directed _ (directed_saturation_terms h _)]
  simp only [final_consequence, comap_comap2, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ hl]
  refine le_antisymm (iSup_le fun x => comap_linear_product_le_saturation (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [saturation_eq_iSup_comap]
  refine iSup_mono fun x => ?_
  have d := x.2.natDegree_le2
  have := natDegree_linear_le_one α β
  rw [mul_comm x.1.1]
  exact comap_le_comap_mul h (by omega) (by omega)

end CompatibleExtension

theorem productSub_const {J : Type} [Fintype J] (S : M.Sub Unit) : (productSub fun _ : J => S) = S.pow J :=
  ext2 fun x => (mem_sigmaTensor_iff _ x).trans mem_step_iff_fixed.symm

theorem isSaturated_const (S : M.Sub Unit) : StructuralData.IsSaturated2 fun e => productSub fun _ : Fin e => S := fun α β e h₀ => by
  simp only [productSub_const]
  refine le_antisymm ?_ (map_le_iff_le_comap2.1 (map_pow_le _ S))
  obtain ⟨s, hs⟩ := exists_leftInverse_shiftMatrix
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc comap2 (shiftMatrix α β e) (S.pow _) ≤ comap2 (shiftMatrix α β e) (comap2 s (S.pow _)) :=
        comap_mono2 _ (map_le_iff_le_comap2.1 (map_pow_le s S))
    _ = S.pow _ := by rw [comap_comap2, hs, SubmoduleModel.Sub.comap_one]

theorem symPowMatrix_mul_shiftMatrix (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symPowMatrix g (e + 1) * shiftMatrix α β e =
      shiftMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * linearForm g 0 + C β * linearForm g 1 := by
    simp only [linearForm, map_add, map_mul]
    ring
  rw [shiftMatrix_eq_multMatrix (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (mulMatrix_mul_coeffMatrix _ (natDegree_coordChange_column_lt g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [mul_shiftMatrix_apply, symPowMatrix, sigmaMatrices, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem map_symPow_eq_comap_inv2 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.comap2 (symPowMatrix (γ⁻¹ : GL (Fin 2) K) e) :=
  map_eq_comap_of_inverse (by rw [← symPowMatrix_mul, Units.inv_mul, symPowMatrix_one])
    (by rw [← symPowMatrix_mul, Units.mul_inv, symPowMatrix_one]) A

theorem is_saturated_comap_symPow (γ : GL (Fin 2) K) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => (a e).comap2 (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [comap_comap2, symPowMatrix_mul_shiftMatrix, ← comap_comap2, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem is_saturated_map_symPow (γ : GL (Fin 2) K) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [map_symPow_eq_comap_inv2] using is_saturated_comap_symPow γ⁻¹ h

end GradedSaturation
end LocalModels
end AuxiliaryTheory
