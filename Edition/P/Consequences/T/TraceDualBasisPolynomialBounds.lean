/- Reading edition
Represents trace pairings of basis and dual elements by reduced polynomial traces, inverts
the resulting matrix through adjugates, and transfers degree and height bounds to show
dual elements are degree compatible.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Consequences.I.IteratedGrowthBoundsForPolynomials
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds
open ArithmeticResults.Curves2.PolynomialGrowthBounds

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def traceFormMatrix (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    tracePolynomial P (A l * A b)

private theorem coe_aeval_gen (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem aeval_mul_eq_smul (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, coe_aeval_gen]

private theorem trace_basis_dual_eq_table (𝓑 : IntegralBasisData F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, aeval_mul_eq_smul, map_smul, 𝓑.trace_dualBasis_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem traceMatrix_det_ne_zero_and_dual_expansion (𝓑 : IntegralBasisData F K) {P : F[X][X]} {y : K}
    (hM : importedIsModel P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (traceFormMatrix P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (traceFormMatrix P A B).det * 𝓑.dual a =
      (∑ b, C ((traceFormMatrix P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have hBetaNe : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have hStepError : ∀ l b, aeval 𝓑.t (tracePolynomial P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← trace_eval_eq_aeval_trace_polynomial hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, aeval_mul_eq_smul, map_smul, smul_eq_mul, IntermediateField.coe_mul, coe_aeval_gen]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (traceFormMatrix P A B) with hMDef
  have hMEntry : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [hMDef, RingHom.mapMatrix_apply, Matrix.map_apply, traceFormMatrix, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, hStepError, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have hDual : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have hMulC : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [hMEntry, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [hDual a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.trace_dualBasis_mul]
    split_ifs <;> simp
  have hDetAux4 : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, hMulC, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at hDetAux4; exact pow_ne_zero _ hBetaNe hDetAux4.symm
  have hDetEq : aeval 𝓑.t (traceFormMatrix P A B).det = M.det := by
    rw [hMDef, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← hDetEq, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [hMulC, Matrix.mul_smul, Matrix.mul_one]
  have hDetMulC : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have hEvalAdjugate : ∀ b, aeval 𝓑.t ((traceFormMatrix P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [hMDef, ← RingHom.map_adjugate]; rfl
  rw [hDetEq, hDual a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, hDetMulC b, hEvalAdjugate, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem table_eq_reducedTrace (𝓑 : IntegralBasisData F K) {P : F[X][X]} {y : K} (hM : importedIsModel P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = tracePolynomial P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← trace_eval_eq_aeval_trace_polynomial hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, aeval_mul_eq_smul, map_smul, trace_basis_dual_eq_table, smul_eq_mul, IntermediateField.coe_mul,
    coe_aeval_gen, coe_aeval_gen, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem exists_polynomial_representation (hG : Good G) (hH : 0 ≤ H) {t y f : K} (h : DegreeCompatible F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ IterateBivariateBound G g 1 H A ∧ IteratePolyBound G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hBH, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.le_growth_iterate 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.lowerTail g)
  have hOneLeIter : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have hHLeIter : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (hAH i j).trans hHLeIter⟩⟩,
    ⟨hBAux.trans hg, fun j => (hBH j).trans hHLeIter⟩, hAB⟩

private theorem degreeCompatible_of_representation (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : IterateBivariateBound G g k H A) (hAbsLogLe : IteratePolyBound G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    DegreeCompatible F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, hAbsLogLe.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (hAbsLogLe.2 j).trans hc, hAB⟩

end Main

theorem dual_basis_degree_compatibility : LiftedTraceAndDualBasisBounds := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM hMon hDegBound hHeight hd
  have hG : Good G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have hHeightNonneg : 0 ≤ height2 P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg _
  have hHNonneg : 0 ≤ H := hHeightNonneg.trans hHeight
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ hHeight
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, ht_zero]; exact hHeightNonneg
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, ht_zero]; exact hHeightNonneg
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => ht_nonneg _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg _) (mem_support_iff.mpr hi))
  have hDegPos : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.le_growth_iterate k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact hDegBound.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, hAbsLogLe, hAB⟩ := exists_polynomial_representation hG hHNonneg hb
    have hStepError := trace_eval_eq_aeval_trace_polynomial hM hMon A
    have hTraceEq : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [aeval_mul_eq_smul, map_smul, smul_eq_mul, IntermediateField.coe_mul, coe_aeval_gen]
    have hDegCastNe : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hDegPos.ne'
    have hB' : IteratePolyBound G g 2 H ((P.natDegree : F[X]) * B) :=
      iterate_poly_bound_nat_cast_mul hG hHNonneg (hDegBound.1.trans (hg1 1)) hAbsLogLe
    have hTraceBound : IteratePolyBound G g 8 H (tracePolynomial P A) := iterate_bound_of_monic_model_operation hG hHNonneg hMon hDegPos hDegBound hPc hA
    have hA' : IterateBivariateBound G g 10 H (C (P.natDegree : F[X]) * A - C (tracePolynomial P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : IteratePolyBound G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          iterate_poly_bound_mono hG hHNonneg (iterate_poly_bound_nat_cast_mul hG hHNonneg (hDegBound.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : IteratePolyBound G g 9 H (if i = 0 then tracePolynomial P A else 0) := by
          split_ifs
          · exact iterate_poly_bound_mono hG hHNonneg hTraceBound (by norm_num)
          · exact polynomial_bound_zero2 (by positivity)
        exact iterate_poly_bound_sub hG hHNonneg h1 h2
    refine degreeCompatible_of_representation hHNonneg (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr hDegPos.ne') hB)
      hA' (iterate_poly_bound_mono hG hHNonneg hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hStepError hAB ⊢
    rw [← hStepError, ← hAB, hTraceEq, map_mul, map_natCast]
    field_simp
  · choose A B hB hA hAbsLogLe hAB using fun l => exists_polynomial_representation (G := G) hG hHNonneg (hω l)
    obtain ⟨hDetAux4, hDual⟩ := traceMatrix_det_ne_zero_and_dual_expansion 𝓑 hM hMon A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, IteratePolyBound G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => iterate_poly_bound_finset_prod hG hHNonneg _ _ (hcard _) fun k _ => hAbsLogLe k
    have hProdBBound : IteratePolyBound G g 4 H (∏ k, B k) := iterate_poly_bound_finset_prod hG hHNonneg _ _ (hcard _) fun k _ => hAbsLogLe k
    have hT : ∀ l b, IteratePolyBound G g 14 H (traceFormMatrix P A B l b) := by
      intro l b
      have h1 : IteratePolyBound G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        iterate_poly_bound_mul hG hHNonneg (hPe l) (hPe b)
      have h2 : IteratePolyBound G g 12 H (tracePolynomial P (A l * A b)) :=
        iterate_bound_of_monic_model_operation hG hHNonneg hMon hDegPos hDegBound hPc (iterate_bivariate_bound_mul hG hHNonneg (hA l) (hA b))
      simp only [traceFormMatrix, Matrix.of_apply]
      exact iterate_poly_bound_mul hG hHNonneg (iterate_poly_bound_mono hG hHNonneg h1 (by norm_num)) h2
    have hMLeIter : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : IteratePolyBound G g 19 H (traceFormMatrix P A B).det := iterate_poly_bound_det hG hHNonneg _ hMLeIter hT
    have hadj : ∀ b a, IteratePolyBound G g 19 H ((traceFormMatrix P A B).adjugate b a) :=
      iterate_poly_bound_adjugate_entry hG hHNonneg _ hMLeIter hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((traceFormMatrix P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with hAPrimeDef2
    have hA' : ∀ a, IterateBivariateBound G g 27 H (A' a) := by
      intro a
      refine iterate_bivariate_bound_finset_sum hG hHNonneg _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : IteratePolyBound G g 21 H ((traceFormMatrix P A B).adjugate b a * ∏ k, B k) :=
        iterate_poly_bound_mul hG hHNonneg (hadj b a) (iterate_poly_bound_mono hG hHNonneg hProdBBound (by norm_num))
      have h2 : IteratePolyBound G g 23 H ((traceFormMatrix P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        iterate_poly_bound_mul hG hHNonneg h1 (iterate_poly_bound_mono hG hHNonneg (hPe b) (by norm_num))
      exact iterate_bivariate_bound_C_mul hG hHNonneg h2 (iterate_bivariate_bound_mono hG hHNonneg (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (traceFormMatrix P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := hDual
    refine ⟨fun a => degreeCompatible_of_representation hHNonneg (hG' 27 (by norm_num)) hDetAux4 (hA' a)
      (iterate_poly_bound_mono hG hHNonneg hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := table_eq_reducedTrace 𝓑 hM hMon A B A' (fun _ => (traceFormMatrix P A B).det) hAB hAB' l l' a
    have hBMulBound : IteratePolyBound G g 21 H (B l * B l') :=
      iterate_poly_bound_mul hG hHNonneg (iterate_poly_bound_mono hG hHNonneg (hAbsLogLe l) (k' := 19) (by norm_num))
        (iterate_poly_bound_mono hG hHNonneg (hAbsLogLe l') (k' := 19) (by norm_num))
    have hD : IteratePolyBound G g 38 H (B l * B l' * (traceFormMatrix P A B).det) :=
      iterate_poly_bound_mono hG hHNonneg (iterate_poly_bound_mul hG hHNonneg hBMulBound (iterate_poly_bound_mono hG hHNonneg hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have hTraceMulBound : IteratePolyBound G g 38 H (tracePolynomial P (A l * A l' * A' a)) :=
      iterate_bound_of_monic_model_operation hG hHNonneg hMon hDegPos hDegBound hPc (iterate_bivariate_bound_mul hG hHNonneg
        (iterate_bivariate_bound_mono hG hHNonneg (iterate_bivariate_bound_mul hG hHNonneg (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.tableBound l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.val_add_le le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := iterate_poly_bound_of_exact_div hG hHNonneg (mul_ne_zero (mul_ne_zero (hB l) (hB l')) hDetAux4) hD hTraceMulBound.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end ArithmeticResults.Curves2
