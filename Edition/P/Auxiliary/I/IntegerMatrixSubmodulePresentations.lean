/- Reading edition
Represents generated rational submodules by integer matrices encoding generators, kernel
constraints, and projections when the generating family contains the top submodule.
-/

module

public import P.Auxiliary.S.SubmoduleExpressionNormalForms
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace SubmodulePresentations
open SubmoduleModel SubmoduleModel.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ ι' κ' : Type}

theorem castMatrix_int (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := by ext; simp
theorem castMatrix_one [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMatrix_zero : intMatrixCast R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem castMatrix_neg (t : Matrix κ ι ℤ) : intMatrixCast R (-t) = -intMatrixCast R t := by ext; simp
theorem castMatrix_selectionMatrix (f : κ → ι) : intMatrixCast R (selectionMatrix ℤ f) = selectionMatrix R f :=
    selection_map (Int.castRingHom R) f
theorem castMatrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) =
    intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrix_fromRows (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    intMatrixCast R (fromRows s t) = fromRows (intMatrixCast R s) (intMatrixCast R t) := fromRows_map ..
theorem castMatrix_fromCols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (fromCols s t) = fromCols (intMatrixCast R s) (intMatrixCast R t) := fromCols_map ..
theorem castMatrix_blockDiagonalPair (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (fromBlocks s 0 0 t) = fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  rw [intMatrixCast, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem exists_unit_smul_intMatrix [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem comap_fromRows_bot (s : Matrix κ ι R) (t : Matrix μ ι R) :
    comap2 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap2 s ⊥ ⊓ comap2 t ⊥ :=
  ext2 fun x => by simp [arithmeticAction_fromRows, funext_iff]

theorem columnSpan_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    span_bounded_elements_eq_top v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (map_mono2 _ ((h i).trans (pow_unit V).ge)).trans (map_pow_le _ V)

theorem columnSpan_fromCols (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span_bounded_elements_eq_top (fromCols v v') (Sum.elim U U') = span_bounded_elements_eq_top v U ⊔
        span_bounded_elements_eq_top v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [span_bounded_elements_eq_top, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem columnSpan_fromBlocks (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span_bounded_elements_eq_top (fromBlocks v 0 0 v') (Sum.elim U U') = (span_bounded_elements_eq_top v U).blockSum
        (span_bounded_elements_eq_top v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.map_one2 (Sub.blockSum _ _), e, map_blockSum_fromCols, map_combine, map_combine, ← columnSpan_fromCols,
      fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem stack_eq_columnSpan_selection (U : κ → M.Sub Unit) : Sub.stack U = span_bounded_elements_eq_top
    (selectionMatrix R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => selectionMatrix R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [selectionMatrix, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [combine_eq_stack_map, e, Sub.map_one2]

theorem map_block_kernel_eq_inf (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.blockSum X' ⊓ comap2 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap2 k ⊥).map p ⊓ (X' ⊓ comap2 k' ⊥).map p' := by
  refine ext2 fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [comap_fromRows_bot, mem_map2, mem_inf2, mem_prod2, mem_comap2, mem_bot2, arithmeticAction_fromBlocks,
      arithmeticAction_fromCols, arithmeticAction_zero_apply,
    arithmeticAction_neg_apply, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure MatrixPresentation (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [matrixIndex : Fintype ρ]
  [fintypeKappa : Fintype κ]
  [fintypeMu2 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] MatrixPresentation.matrixIndex MatrixPresentation.fintypeKappa MatrixPresentation.fintypeMu2

namespace MatrixPresentation
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : SubmoduleModel.{u} R}

def eval (d : MatrixPresentation A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (span_bounded_elements_eq_top (intMatrixCast R d.v) (fun i => U (d.a i)) ⊓ comap2 (intMatrixCast R d.k) ⊥).map (intMatrixCast R d.p)

def gen (a : A) : MatrixPresentation A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : MatrixPresentation A ι) : MatrixPresentation A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def inf2 (d d' : MatrixPresentation A ι) : MatrixPresentation A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem eval_gen (a : A) : (gen a).eval U = U a := by
  change (span_bounded_elements_eq_top (intMatrixCast R (1 : Matrix Unit Unit ℤ)) (fun _ =>
      U a) ⊓ comap2 (intMatrixCast R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (intMatrixCast R (1 : Matrix Unit Unit ℤ)) = U a
  rw [castMatrix_one, castMatrix_zero, comap_zero2, inf_top_eq, Sub.map_one2, span_bounded_elements_eq_top,
      Finset.univ_unique, Finset.sup_singleton]
  exact Sub.map_one2 _

theorem eval_map2 (t : Matrix κ ι ℤ) (d : MatrixPresentation A ι) : (d.map t).eval U = (d.eval U).map (intMatrixCast R t) := by
  rw [eval, eval, Sub.map_map2, ← castMatrix_mul]; rfl

theorem eval_inf (d d' : MatrixPresentation A ι) : (d.inf2 d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← map_block_kernel_eq_inf, ← columnSpan_fromBlocks, ← e, ← castMatrix_blockDiagonalPair,
      ← castMatrix_blockDiagonalPair, ← castMatrix_neg,
    ← castMatrix_fromCols, ← castMatrix_fromRows, ← castMatrix_zero, ← castMatrix_fromCols]
  rfl

theorem exists_presentation_of_generated {M : SubmoduleModel.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : Generated (Set.range U) ι S) : ∃ d : MatrixPresentation A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.exists_gaussian_dim
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := exists_unit_smul_intMatrix k
  obtain ⟨c', p', hc', rfl⟩ := exists_unit_smul_intMatrix p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selectionMatrix ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [map_smul_of_isUnit hc', comap_smul_of_isUnit hc, stack_eq_columnSpan_selection, ← funext ha, ← castMatrix_selectionMatrix (R := ℚ)]
  rfl

theorem exists_dim_formula {M : FiniteRankModel.{u} R} (U : A → M.Sub Unit) (d : MatrixPresentation A ι) :
    FiniteRankModel.size2 (M := M) (d.eval U) =
    FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top (intMatrixCast R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top (intMatrixCast R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := span_bounded_elements_eq_top (intMatrixCast R d.v) fun i => U (d.a i)
  have h₁ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast R d.k) X
  have h₂ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast R (fromRows d.k d.p)) X
  have h₃ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast R d.p) (X ⊓ comap2 (intMatrixCast R d.k) ⊥)
  rw [inf_assoc, ← comap_fromRows_bot, ← castMatrix_fromRows] at h₃
  rw [castMatrix_mul, castMatrix_mul, ← map_combine, ← map_combine, eval]
  linarith
end MatrixPresentation

end SubmodulePresentations
end AuxiliaryTheory
