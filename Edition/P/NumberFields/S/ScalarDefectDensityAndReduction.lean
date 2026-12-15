/- Reading edition
Extends scalar defect identities from a dense family using a lattice distance bound and
combines them with Witt reduction properties to obtain reduction dimension estimates.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData
import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
import P.Auxiliary.R.RelativeDimensionAndBlockOperations
import P.Auxiliary.S.SubmoduleMembershipAndMatrixActions
import P.Auxiliary.V.ValuedModularLatticesAndCompleteness
import P.NumberFields.F.FrobeniusKroneckerDimensionSplitting

section

open scoped ENNReal
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
  [DecidableEq ι]

private theorem restrict_scalars_smul_one (b : Basis n R S) (c : S) :
    restrictScalarsMatrix b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [restrictScalarsMatrix, h, Matrix.one_apply]

private theorem expand_scalar_matrix_mul [Fintype ι] (b : Basis n R S) (c c' : S) :
    restrictScalarsMatrix b (c • (1 : Matrix ι ι S)) * restrictScalarsMatrix b (c' • (1 : Matrix ι ι S)) =
      restrictScalarsMatrix b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [restrict_scalars_smul_one, restrict_scalars_smul_one, restrict_scalars_smul_one, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem restrict_scalars_algebra_map_smul_one [Fintype ι] (b : Basis n R S) (r : R) :
    restrictScalarsMatrix b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [restrict_scalars_smul_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 =
      i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem repr_coe_of_integral_basis (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem cast_expand_eq_expand_integral_matrix [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽)
    (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : intMatrixCast ℚ (restrictScalarsMatrix ω t) = restrictScalarsMatrix b (toFieldMatrix t) := by
  ext k i
  simp only [intMatrixCast, restrictScalarsMatrix, toFieldMatrix, Matrix.map_apply, Matrix.of_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, repr_coe_of_integral_basis ω b hb]

end Cast

private theorem map_integral_scalar_matrix {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [toFieldMatrix, h]

private theorem cast_int_scalar_matrix {ι : Type} [DecidableEq ι] (q : ℤ) :
    intMatrixCast ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
        smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : ArithmeticModel} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem frobenius_lift_eq_inf_scalar_comap {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.placeImage ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.placeImage ℓ S).comap2 (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.frobeniusLift_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [cast_int_scalar_matrix, SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.comap_one,
      top_inf_eq,
    AuxiliaryTheory.ArithmeticModel.lift_top2] at h

private theorem local_defect_eq_rel_of_stable {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (S : A.M.Sub κ)
    (ht : S.map (intMatrixCast ℚ t) = S) (hs : S.map (intMatrixCast ℚ s) = S) :
    A.localMapDefect ℓ t S = (A.pl ℓ).T.rel (A.placeImage ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have hMapLe : (A.placeImage ℓ S).map t ≤ A.placeImage ℓ S := (A.map_frobenius_lift2 ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.placeImage ℓ S).map s ≤ A.placeImage ℓ S := (A.map_frobenius_lift2 ℓ s S).trans_eq (by rw [hs])
  have hLePow : A.placeImage ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.pure2 ℓ S).1).2.1
  have hMapEq : (A.placeImage ℓ S).map t = A.placeImage ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf hMapLe (SubmoduleModel.Sub.map_mono2 t hLePow)) ?_
    have hc : (A.placeImage ℓ S).comap2 t ≤ (A.placeImage ℓ S).comap2 (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← SubmoduleModel.Sub.comap_comap2]
      exact SubmoduleModel.Sub.comap_mono2 t (SubmoduleModel.Sub.map_le_iff_le_comap2.1 hXs)
    have hInfLe : (A.pl ℓ).T.o.pow κ ⊓ (A.placeImage ℓ S).comap2 t ≤ A.placeImage ℓ S :=
      (inf_le_inf_left _ hc).trans (frobenius_lift_eq_inf_scalar_comap ℓ hq S).ge
    rw [inf_comm, ← SubmoduleModel.Sub.map_inf_comap]
    exact SubmoduleModel.Sub.map_mono2 t hInfLe
  rw [AuxiliaryTheory.ArithmeticModel.localMapDefect, ht]
  refine MeasuredSystem2.rel_eq_of_inf_eq (A.pl ℓ).T.toMeasuredSystem ?_
  rw [inf_eq_right.2 hMapLe, hMapEq]

private theorem local_defect_sum_of_scalar_products {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (htSpec : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (intMatrixCast ℚ t) = S) :
    A.localMapDefect ℓ s S + A.localMapDefect ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FiniteRankModel.size2 S) := by
  have hComapBot : SubmoduleModel.Sub.comap2 (intMatrixCast ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc SubmoduleModel.Sub.comap2 (intMatrixCast ℚ s) ⊥ ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ s) (SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) ⊥) :=
          SubmoduleModel.Sub.comap_mono2 _ bot_le
      _ = SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (t * s)) ⊥ := by
          rw [SubmoduleModel.Sub.comap_comap2]
          congr 1
          ext i j
          simp [intMatrixCast, Matrix.mul_apply]
      _ = ⊥ := by
        rw [htSpec, cast_int_scalar_matrix, SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
            SubmoduleModel.Sub.comap_one]
  have h := AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ s t S
  have hFix : AuxiliaryTheory.ArithmeticModel.commutant_bound_of_pow_sub t S = S := ht
  have hDefectZero : A.localMapDefect ℓ (1 : Matrix κ κ ℤ) S = 0 := AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ (Matrix.mul_one 1) S
  have hOneFix : AuxiliaryTheory.ArithmeticModel.commutant_bound_of_pow_sub (1 : Matrix κ κ ℤ) S = S := by
    show S.map (intMatrixCast ℚ 1) = S
    rw [intMatrixCast, Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleModel.Sub.map_one2]
  have hk : AuxiliaryTheory.ArithmeticModel.nsmul_eq_zero_of_mem_kernel s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hComapBot, inf_bot_eq]
  rw [hFix, hk, AuxiliaryTheory.ArithmeticModel.lift_bot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hst,
    AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_smul ℓ hq, hDefectZero, zero_add, hOneFix] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [ValuedLattice L]

private theorem abs_sub_le_dist_of_monotone_sum {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * ValuedLattice.dist2 x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * ValuedLattice.dist2 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [ValuedLattice.dist2]
    linarith
  have h₂ : F y - F x ≤ c * ValuedLattice.dist2 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [ValuedLattice.dist2]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem eq_mul_val_of_lipschitz_of_dense {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hWitness : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * ValuedLattice.dist2 x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ ValuedLattice.dist2 x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ ValuedLattice.dist2 x y :=
        (ValuedLattice.abs_val_sub_le_valDist y x).trans_eq (ValuedLattice.valDist_comm y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hWitness])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := ValuedLattice.valDist_nonneg x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hWitness]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem extend_scalar_defect_by_density : ScalarDefectExtensionByDensity := by
  intro hS2 hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with hqDef
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [hqDef] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [hqDef] using h
  obtain ⟨a', ha'⟩ := hdvd
  have hAPrimeNeZero : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hWitness : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by
    simp [hqDef, padicValInt, Int.natAbs_abs]
  set t := restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with htDef
  set s := restrictScalarsMatrix ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hsDef2
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hsDef2, htDef, expand_scalar_matrix_mul, mul_comm, ← ha', hqc, restrict_scalars_algebra_map_smul_one]
  have htSpec : t * s = q • 1 := by
    rw [hsDef2, htDef, expand_scalar_matrix_mul, ← ha', hqc, restrict_scalars_algebra_map_smul_one]
  have hForallC : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (intMatrixCast ℚ (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [cast_expand_eq_expand_integral_matrix ω E.b E.b_eq, map_integral_scalar_matrix, ← E.st.map,
        SubmoduleModel.Sub.map_smul_of_isUnit hc'.isUnit,
      SubmoduleModel.Sub.map_one2]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.localMapDefect ℓ s (E.st.e ι S) + A.localMapDefect ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FiniteRankModel.size2 S) := by
    intro S
    rw [local_defect_sum_of_scalar_products ℓ hq hst htSpec _ (hForallC a ha S), E.st.size2, hd, mul_assoc]
  have hTFinite : ∀ S : E.B.M.Sub ι, A.localMapDefect ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hSFinite : ∀ S : E.B.M.Sub ι, A.localMapDefect ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intMatrixCast ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intMatrixCast ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.localMapDefect ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [local_defect_eq_rel_of_stable ℓ hq hwu _ (hu S) (hw' S), local_defect_eq_rel_of_stable ℓ hq hwu _ (hu S') (hw' S')]
    exact MeasuredSystem2.rel_mono_left _ ((A.placeImage ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hMonoST := hmono hst (hForallC a ha) (hForallC a' hAPrimeNeZero)
  have hMonoTS := hmono htSpec (hForallC a' hAPrimeNeZero) (hForallC a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.localMapDefect ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.localMapDefect ℓ s (E.st.e ι S)).toReal with hG
  have hFMono : Monotone F := fun S S' h => ENNReal.toReal_mono (hTFinite S') (hMonoST h)
  have hGMono : Monotone G := fun S S' h => ENNReal.toReal_mono (hSFinite S') (hMonoTS h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hSFinite S) (hTFinite S),
        ENNReal.toReal_ofReal (mul_nonneg hc (FiniteRankModel.dim_nonneg S))] at h
    rw [FiniteRankModel.val_eq_dim, ← h, hF, hG]
    ring
  have hlip := abs_sub_le_dist_of_monotone_sum hFMono hGMono hFG
  have hFEq : ∀ S', E.B.Generated S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal
        (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg S')),
      FiniteRankModel.val_eq_dim]
  have key := eq_mul_val_of_lipschitz_of_dense hc (Nat.cast_nonneg _) hlip _ hFEq
      (fun S ε hε => (hS2 A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hTFinite S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FiniteRankModel.val_eq_dim]

end ArithmeticCore.NumberFields

end

section

open scoped Kronecker
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Matrix ReductionPreservesDimension2

namespace ScalarDefectReduction

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem cast_expand_scalar_eq_kronecker {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : 𝓞 𝔽) :
    intMatrixCast K (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ leftMulMatrixCast ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [restrictScalarsMatrix, intMatrixCast, leftMulMatrixCast, Matrix.one_apply]
  · simp [restrictScalarsMatrix, intMatrixCast, leftMulMatrixCast, Matrix.one_apply, h]

theorem restrict_scalars_integral_matrix2 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : restrictScalarsMatrix b (toFieldMatrix t) = intMatrixCast ℚ (restrictScalarsMatrix ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem ring_hom_eq_sum_basis_repr {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem frobenius_row_mul_left_mul_matrix {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
    (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : frobeniusVandermonde P ω τ f * leftMulMatrixCast (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * frobeniusVandermonde P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [frobeniusVandermonde, leftMulMatrixCast, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, ring_hom_eq_sum_basis_repr ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end ScalarDefectReduction

open ScalarDefectReduction in
theorem reduction_dimension_of_scalar_defect : ReductionDimensionFromScalarDefect := by
  intro hprime hHyp A 𝔽 _ _ ω E hEmbed π ι _ S
  classical
  obtain ⟨P, hP2⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* algClosureZMod P := Pair.upper_companion ⟨P, hP2⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 hP2
  obtain ⟨f, hfProp, hf⟩ := card_residue_eq_prime_pow (P : ℕ) τ
  obtain ⟨a, b, ha0, hBaseCoordNeZero, hTauZero, hva, hvb, hbAux⟩ := exists_uniformizer_and_annihilator (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := leftMulMatrix_factor_vandermonde (P : ℕ) ω τ hf hbAux
  set V := frobeniusVandermonde (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [toFieldMatrix, h]
    rw [e, arithmeticAction_smul_apply, arithmeticAction_one_apply]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [toFieldMatrix, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, arithmeticAction_smul_apply, arithmeticAction_one_apply, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have hRedMap : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map
      (intMatrixCast ℚ (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, restrict_scalars_integral_matrix2 ω E.b_eq]
  have hstab : ∀ c, BoundedTensorSublattice X (leftMulMatrixCast ω c) := by
    intro c
    rw [BoundedTensorSublattice, ← cast_expand_scalar_eq_kronecker]
    refine (A.red_shift_bounds P _ _).1.trans ?_
    rw [hRedMap]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have hDimDrop : ∀ c : 𝓞 𝔽, c ≠ 0 → FiniteRankModel.size2 X - FiniteRankModel.size2
      (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteRankModel.size2 S := by
    intro c hc
    have h2 := (A.red_shift_bounds P (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [hRedMap, smul_eq c hc, cast_expand_scalar_eq_kronecker] at h2
    have hidx := hHyp A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteRankModel.size2 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X)
        (B := X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FiniteRankModel.size2 X = ((A.res P).M.rel X
        (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c))).toReal +
        FiniteRankModel.size2 (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c)) := by
      rw [FiniteRankModel.size2, hsplit, ENNReal.toReal_add (FiniteRankModel.rel_ne_top _ _) (FiniteRankModel.rel_ne_top _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteRankModel.size2 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hDimX : FiniteRankModel.size2 X = (finrank ℚ 𝔽 : ℝ) * FiniteRankModel.size2 S := by
    rw [hX, A.dim_red, E.st.size2, Fintype.card_fin]
  have hDimNonneg : 0 ≤ FiniteRankModel.size2 S := ENNReal.toReal_nonneg
  have hDimPow : ∀ i : ℕ, FiniteRankModel.size2 (X.map (blockDiagonalMatrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      FiniteRankModel.size2 (X.map (residueBasisMatrix ω ⟨P, hP2⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [blockDiagonalMatrix, residueBasisMatrix, hτ]
    | succ i ih =>
      rw [← ih, ← hEmbed P (blockDiagonalMatrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [blockDiagonalMatrix, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FiniteRankModel.size2 (X.map (residueBasisMatrix ω ⟨P, hP2⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (exists_distinct_frobenius_powers (P : ℕ) τ hf i.2 j.2
        (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (exists_distinct_frobenius_powers (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := dim_map_kronecker_eq_sum (leftMulMatrixCast (K := algClosureZMod P) ω) V
      (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (frobenius_row_mul_left_mul_matrix ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FiniteRankModel.size2 (X.map (blockDiagonalMatrix ι (V i))) = L := fun i => hDimPow i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hVZero : V * leftMulMatrixCast (K := algClosureZMod P) ω a = 0 := by
    rw [hV, frobenius_row_mul_left_mul_matrix, hTauZero]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hStab := dim_map_add_kernel_le V X hVZero (hstab a)
  have hca := hDimDrop a ha0
  have hC2 := dim_map_factored_le X C V hC
  have hcb := hDimDrop b hBaseCoordNeZero
  have hValA : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hValB : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast hfProp
  show FiniteRankModel.size2 (X.map (residueBasisMatrix ω ⟨P, hP2⟩ ι)) = FiniteRankModel.size2 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FiniteRankModel.size2 S := by nlinarith
  have h2 : (f : ℝ) * FiniteRankModel.size2 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end ArithmeticCore.NumberFields

end

end
