/- Reading edition
Combines bounded coordinate certificates with a root height estimate and numerical bounds
on the certificate size to control heights of a common zero.
-/

module
public import P.Arithmetic.E.EffectiveCommonZeroCertificateStatements
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Arithmetic.T.TowerAndIntegralSizeLemmas

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
open MvPolynomial StatementData ArithmeticCore.V.Vojta
open Fintype (card)

namespace CommonZeroHeightAssembly

theorem height_factor_le_cube_mul {e M S L : ℝ} (hMNonneg25 : 0 ≤ M) (hM : M + 2 ≤ e) (hLNonneg24 : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL hLNonneg24 (by linarith)
  have hProdLeCube : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have hProdNonneg : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hMNonneg25 hLNonneg24)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right hProdLeCube (by linarith)

theorem ht_nonneg {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_nat_cast_le_log {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), ArithmeticResults.height_algebraMap_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem num_vars_add_two_le_certificate_bound (M g : ℕ) : M + 2 ≤ ArithmeticCore.HeightGrowth.certificateBound M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end CommonZeroHeightAssembly

open CommonZeroHeightAssembly in
theorem common_zero_height_of_certificates : CommonZeroHeightAssembly := by
  classical
  intro hMain hRoot γ ι κ F _ _ _ _ _ M g Y c hM hY hCond
  obtain ⟨y, n, P, hy, hl⟩ := hMain γ ι κ F M g Y c hM hY hCond
  have hBound := num_vars_add_two_le_certificate_bound M g
  set e := ArithmeticCore.HeightGrowth.certificateBound M g
  have hIntegralDeg : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, hNonzero, homogeneousEvaluation⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) hNonzero homogeneousEvaluation)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (hIntegralDeg l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (ArithmeticCore.UniformSelection.ExplicitInequalities2.FactorizationProof.finrank_adjoin_le_prod_minpoly _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hIntegralDeg l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hIntegralDeg l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have hAlgebraMapEval : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg _
  have hLogNonneg : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have hLogLe : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast hBound
  have hMainBound := height_factor_le_cube_mul (Nat.cast_nonneg M) hM2 hLogNonneg hLogLe hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, hNonzero, homogeneousEvaluation⟩⟩ := hl l
    · have hzEq : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [hzEq]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := height_nat_cast_le_log hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have hMapEq : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) hNonzero
      rw [← hMapEq] at hne'
      have hEvalZero : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact homogeneousEvaluation
      rw [← hMapEq] at hEvalZero
      have hb := hRoot (γ ⊕ ι) K e (P l) c' (z l) hPb hne' hEvalZero
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ArithmeticResults.height_algebraMap_eq]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => height_nat_cast_le_log (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := hMainBound
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((hAlgebraMapEval (Y i)).trans (hy i)).trans (map_zero _).symm

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
