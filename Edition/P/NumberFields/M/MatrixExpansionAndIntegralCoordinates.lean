/- Reading edition
Shows how tensoring matrices with identities and expanding entries in integral bases
preserve injectivity, and computes the resulting height and row support bounds.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData
import P.Auxiliary.R.RationalMatrixKernelsAndDegrees
import P.Auxiliary.S.SubmoduleBlockCalculusAndTau

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace IntegralMatrixExpansion

section ModuleBasics
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem arithmeticAction_tensor_identity [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    act2 W (intMatrixCast R (matrixTensorIdentity n t)) y = fun p => act2 W (intMatrixCast R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arithmeticAction_apply, arithmeticAction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [intMatrixCast, matrixTensorIdentity, Ne.symm hc]) (by simp)]
  simp [intMatrixCast, matrixTensorIdentity]

theorem matrix_tensor_identity_selection_matrix (f : κ → ι) : matrixTensorIdentity n (selectionMatrix ℤ f) = selectionMatrix ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, selectionMatrix, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem tensor_identity_equivMatrix (e : ι ≃ κ) : matrixTensorIdentity n (equivMatrix ℤ e) = equivMatrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, equivMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end ModuleBasics

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem restrict_scalars_int_matrix_cast2 (t : Matrix κ ι ℤ) : restrictScalarsMatrix b (intMatrixCast 𝔽 t) = intMatrixCast ℚ (matrixTensorIdentity n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [restrictScalarsMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply, matrixTensorIdentity]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem castMatrix_selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : intMatrixCast R (selectionMatrix ℤ f) = selectionMatrix R f := selection_map (Int.castRingHom R) f

theorem intMatrixCast_permMatrix (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (equivMatrix ℤ e) = equivMatrix R e := by
  funext k i; simp [intMatrixCast, equivMatrix, apply_ite (Int.cast : ℤ → R)]

theorem restrict_scalars_selection_matrix2 (f : κ → ι) : restrictScalarsMatrix b (selectionMatrix 𝔽 f) = selectionMatrix ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← castMatrix_selectionMatrix, restrict_scalars_int_matrix_cast2, matrix_tensor_identity_selection_matrix, castMatrix_selectionMatrix]

end Regular

section Stable
variable {A : ArithmeticModel} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FiniteRankModel.{0} 𝔽} (st : RestrictionOfScalars b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem e_block_sum (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n).symm (ArithmeticModel.blockSum2 (st.e ι S) (st.e κ S')) := by
  have h : (S.blockSum S' : N.Sub (ι ⊕ κ)) = S.comap2 (selectionMatrix 𝔽 Sum.inl) ⊓ S'.comap2 (selectionMatrix 𝔽 Sum.inr) :=
    SubmoduleModel.Sub.ext2 fun x => by
      simp only [SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_selection_apply]; rfl
  rw [h, map_inf, st.comap, st.comap, restrict_scalars_selection_matrix2, restrict_scalars_selection_matrix2]
  refine SubmoduleModel.Sub.ext2 fun x => ?_
  simp only [SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_selection_apply, MatrixAndDegreeTheory.mem_reindex, SubmoduleModel.Sub.mem_prod2]
  rfl

end Stable

theorem tau_projLeft_sumProdDistrib {A : ArithmeticModel} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.tau2 (projLeft (ι × n) (κ × n)) (ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n) X) = A.tau2 (matrixTensorIdentity n (projLeft ι κ)) X := by
  have h : (matrixTensorIdentity n (projLeft ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      projLeft (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixTensorIdentity, projLeft, eq_comm]
    · simp [matrixTensorIdentity, projLeft]
  rw [← h]
  exact GeneratedSubmoduleCone.tau_reindex _ _ _ _

section FintypeIndices
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem matrixHeight_tensor_identity [Nonempty n] (g : Matrix κ ι ℤ) : matrixHeight (matrixTensorIdentity n g) = matrixHeight g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixTensorIdentity, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixTensorIdentity n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixTensorIdentity]

omit [Fintype κ] in
theorem tensor_identity_mulVec (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixTensorIdentity n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixTensorIdentity, ite_mul]

omit [Fintype κ] in
theorem tensor_identity_mulVec_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixTensorIdentity n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← tensor_identity_mulVec, ← tensor_identity_mulVec, h]
  exact congrFun (hg h') i

theorem logRowSupport_tensor_identity (g : Matrix κ ι ℤ) : logRowSupport (matrixTensorIdentity n g) = Fintype.card n * logRowSupport g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixTensorIdentity n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixTensorIdentity]
    · intro i h
      simp_all [matrixTensorIdentity]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixTensorIdentity]
    · intro i _
      rfl
  unfold logRowSupport
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end FintypeIndices

section NumberFieldBasis
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithmeticModel2 A 𝔽} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include hBAdmissible2

theorem matrix_cost_ne_top_of_generated (d : DegreeTheory A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.Generated S) : B.globalMapDefect t S ≠ ∞ := by
  have h := d.summable (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (hBAdmissible2.st.e ι S) (hBAdmissible2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalMapDefect (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (hBAdmissible2.st.e ι S) = finrank ℚ 𝔽 * B.globalMapDefect t S := by
    simp only [ArithmeticModel.globalMapDefect, ← hBAdmissible2.tau, ArithmeticModel2.globalMapDefect, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end NumberFieldBasis

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def expandIntegralMatrix (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem repr_coe_eq_integral_repr {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem restrict_scalars_integral_matrix {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    restrictScalarsMatrix b (toFieldMatrix g) = intMatrixCast ℚ (expandIntegralMatrix ω g) := by
  funext k i
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, expandIntegralMatrix, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    repr_coe_eq_integral_repr ω hb]

omit [NumberField 𝔽] in
theorem expandIntegralMatrix_mulVec (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (expandIntegralMatrix ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hReprSum : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hReprSum] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, expandIntegralMatrix]

omit [NumberField 𝔽] in
theorem expandIntegralMatrix_injective {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (expandIntegralMatrix ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← expandIntegralMatrix_mulVec, ← expandIntegralMatrix_mulVec, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem rowLogCost_le_sizeLogCost {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logRowSupport g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logRowSupport
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem logHouse_nonneg5 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ logHouse x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_root_discriminant_nonneg4 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDiscriminant 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : IntegralBasisBounds 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : ArithmeticModel} (d : DegreeTheory A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithmeticModel2 A 𝔽} (good : IntegralBasisBounds 𝔽 ω) (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B)

theorem finrank_rat_cast_pos9 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end IntegralMatrixExpansion

end ArithmeticCore.NumberFields
