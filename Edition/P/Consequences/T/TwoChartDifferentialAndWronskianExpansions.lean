/- Reading edition
Combines polynomial expansion hypotheses for regular differential coefficients and their
Wronskians with the inverse parameter transformation to obtain bounded expansions on both
charts.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section Helpers
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma exists_uniform_polynomial_bounds [NumberField F] {ι : Type} [Finite ι] (p : ι → F[X]) :
    ∃ (n : ℕ) (H : ℝ), ∀ i, (p i).natDegree ≤ n ∧ ∀ j, ht ((p i).coeff j) ≤ H := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun i => (p i).natDegree, |ht (0 : F)| +
    ∑ i, ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)|,
    fun i => ⟨Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i), fun j => ?_⟩⟩
  have h0 : 0 ≤ |ht (0 : F)| := abs_nonneg _
  have hi : ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)| ≤
      ∑ i', ∑ j ∈ Finset.range ((p i').natDegree + 1), |ht ((p i').coeff j)| :=
    Finset.single_le_sum (f := fun i' => ∑ j ∈ Finset.range ((p i').natDegree + 1),
      |ht ((p i').coeff j)|) (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  by_cases hj : j ≤ (p i).natDegree
  · have hle : |ht ((p i).coeff j)| ≤
        ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)| :=
      Finset.single_le_sum (f := fun j => |ht ((p i).coeff j)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    linarith [le_abs_self (ht ((p i).coeff j))]
  · have hs : 0 ≤ ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj)]
    linarith [le_abs_self (ht (0 : F))]

private lemma exists_grid_bounds_of_expansion [NumberField F] (𝓑 : IntegralBasisData F K) {ι : Type} [Fintype ι]
    (v : ι → K) (f : K)
    (h : ∃ c : Fin (𝓑.m + 1) → ι → F[X], f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i) :
    ∃ n H, 𝓑.BoundedBasisRepr n H v f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, H, hb⟩ := exists_uniform_polynomial_bounds fun x : Fin (𝓑.m + 1) × ι => c x.1 x.2
  exact ⟨n, H, c, fun l i => hb (l, i), hc⟩

private lemma exists_inv_grid_bounds_of_expansion [NumberField F] (𝓑 : IntegralBasisData F K) {ι : Type} [Fintype ι]
    (v : ι → K) (f : K)
    (h : ∃ c : Fin (𝓑.m + 1) → ι → F[X],
      f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i) :
    ∃ n H, 𝓑.InverseGridExtension n H v f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, H, hb⟩ := exists_uniform_polynomial_bounds fun x : Fin (𝓑.m + 1) × ι => c x.1 x.2
  exact ⟨n, H, c, fun l i => hb (l, i), hc⟩

private lemma isIntegral_of_mul_closed_expansion (x : K) {m : ℕ} (v : Fin (m + 1) → K) (hWitness : v 0 = 1)
    (q : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])
    (hq : ∀ l l', v l * v l' = ∑ a, aeval x (q l l' a) * v a) (f : K)
    (hf : ∃ c : Fin (m + 1) → F[X], f = ∑ l, aeval x (c l) * v l) :
    IsIntegral (Algebra.adjoin F {x}) f := by
  let N : Submodule (Algebra.adjoin F {x}) K := Submodule.span (Algebra.adjoin F {x}) (Set.range v)
  have hmem : ∀ (p : F[X]) (a : Fin (m + 1)), aeval x p * v a ∈ N := fun p a => by
    simpa [Subalgebra.smul_def] using
      N.smul_mem (⟨aeval x p, aeval_mem_adjoin_singleton F x⟩ : Algebra.adjoin F {x})
        (Submodule.subset_span ⟨a, rfl⟩ : v a ∈ N)
  obtain ⟨c, hc⟩ := hf
  have hStep17 : ∀ a, f * v a ∈ N := fun a => by
    rw [hc, Finset.sum_mul]
    refine N.sum_mem fun l _ => ?_
    rw [mul_assoc, hq, Finset.mul_sum]
    refine N.sum_mem fun b _ => ?_
    rw [← mul_assoc, ← map_mul]
    exact hmem _ _
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range v)) f
    fun n hn => ?_
  · intro h
    have h1 : (1 : K) ∈ N := hWitness ▸ Submodule.subset_span ⟨0, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hn
    rw [smul_eq_mul, Finset.mul_sum]
    refine N.sum_mem fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
    simpa [Subalgebra.smul_def] using N.smul_mem (d i) (hStep17 i)

private lemma scaled_basis_mul_eq_reflected_sum (𝓑 : IntegralBasisData F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') = ∑ a, aeval 𝓑.t⁻¹
      ((𝓑.table l l' a).reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have hPos12 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let _ : Invertible 𝓑.t := invertibleOfNonzero hPos12
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : 𝓑.table l l' a = 0
  · simp [hp]
  have hle := 𝓑.tableBound l l' a hp
  have key := eval₂_reflect_mul_pow (algebraMap F K) 𝓑.t (𝓑.d l + 𝓑.d l' - 𝓑.d a)
    (𝓑.table l l' a) (by omega)
  rw [invOf_eq_inv] at key
  have hN : 𝓑.d l + 𝓑.d l' = (𝓑.d l + 𝓑.d l' - 𝓑.d a) + 𝓑.d a := by omega
  generalize 𝓑.d l + 𝓑.d l' - 𝓑.d a = e at key hN ⊢
  rw [aeval_def, aeval_def, ← key, ← pow_add, hN, pow_add]
  field_simp

private lemma isIntegral_iff_exists_basis_repr (𝓑 : IntegralBasisData F K)
    (h : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) (f : K) :
    IsIntegral (Algebra.adjoin F {𝓑.t}) f ↔
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l :=
  ⟨h f, isIntegral_of_mul_closed_expansion 𝓑.t (⇑𝓑.ω) 𝓑.atZero 𝓑.table 𝓑.mul_eq f⟩

private lemma isIntegral_inv_iff_expansion (𝓑 : IntegralBasisData F K)
    (h : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (f : K) :
    IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f ↔
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) :=
  ⟨h f, isIntegral_of_mul_closed_expansion 𝓑.t⁻¹ (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
    (by simp [𝓑.atZero, 𝓑.d_zero]) _ (scaled_basis_mul_eq_reflected_sum 𝓑) f⟩

private lemma regular_coeff_inv_parameter {t s : K} (ht : t ≠ 0) (h : IsRegularDifferentialCoeff F t s) :
    IsRegularDifferentialCoeff F t⁻¹ (-(t ^ 2) * s) := by
  unfold IsRegularDifferentialCoeff at h ⊢
  convert h using 1
  rw [Derivation.leibniz_inv, smul_smul]
  congr 1
  field_simp

private lemma scaled_derivation_inv_eq_one (𝓑 : IntegralBasisData F K) : ((-(𝓑.t ^ 2)) • 𝓑.D) 𝓑.t⁻¹ = 1 := by
  have hPos12 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  rw [Derivation.smul_apply, Derivation.leibniz_inv, 𝓑.hTrans4, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma inv_chart_generator_eq_signed (𝓑 : IntegralBasisData F K) (j : Option (Fin (𝓑.m + 1))) :
    j.elim 1 (fun l => ((-(𝓑.t ^ 2)) • 𝓑.D) (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) =
      algebraMap F K (j.elim (1 : F) fun _ => -1) * 𝓑.inverseChartDerivativeGenerator j := by
  cases j with
  | none => simp [IntegralBasisData.inverseChartDerivativeGenerator]
  | some l => simp [IntegralBasisData.inverseChartDerivativeGenerator]

private lemma wronskian_inv_parameter (𝓑 : IntegralBasisData F K) (a b : 𝓑.Index2) :
    -(𝓑.t ^ 2) * 𝓑.s a * ((-(𝓑.t ^ 2)) • 𝓑.D) (-(𝓑.t ^ 2) * 𝓑.s b) -
      -(𝓑.t ^ 2) * 𝓑.s b * ((-(𝓑.t ^ 2)) • 𝓑.D) (-(𝓑.t ^ 2) * 𝓑.s a) =
      -(𝓑.t ^ 6 * 𝓑.wronskian2 a b) := by
  simp only [Derivation.smul_apply, Derivation.leibniz, Derivation.leibniz_pow, map_neg, 𝓑.hTrans4,
    smul_eq_mul, nsmul_eq_mul, IntegralBasisData.wronskian2]
  ring

end Helpers

theorem two_chart_expansions_of_regular_forms : TwoChartExpansionReduction := by
  intro hF hW F K _ _ _ _ 𝓑 P y g H hS a b
  have hPos12 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  have hStepError : Transcendental F 𝓑.t⁻¹ := fun h => 𝓑.transcendental (IsAlgebraic.inv_iff.1 h)
  have hfin := isIntegral_iff_exists_basis_repr 𝓑 hS.integral
  have hinf := isIntegral_inv_iff_expansion 𝓑 hS.integral_inv
  have hRegular9 : ∀ a, IsRegularDifferentialCoeff F 𝓑.t⁻¹ (-(𝓑.t ^ 2) * 𝓑.s a) := fun a =>
    regular_coeff_inv_parameter hPos12 (hS.smooth a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exists_grid_bounds_of_expansion 𝓑 _ _ (hF F K 𝓑.t 𝓑.m 𝓑.ω 𝓑.D (𝓑.s a) hS.saturated_of_lift_base 𝓑.transcendental
      𝓑.hTrans4 hfin (hS.smooth a))
  · obtain ⟨c, hc⟩ := hF F K 𝓑.t⁻¹ 𝓑.m (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) ((-(𝓑.t ^ 2)) • 𝓑.D)
      (-(𝓑.t ^ 2) * 𝓑.s a) hS.saturated_of_lift_base hStepError (scaled_derivation_inv_eq_one 𝓑) hinf (hRegular9 a)
    refine exists_inv_grid_bounds_of_expansion 𝓑 _ _
      ⟨fun l i => C (-(i.elim (1 : F) fun _ => -1)) * c l i, ?_⟩
    have hneg : 𝓑.t ^ 2 * 𝓑.s a = -(-(𝓑.t ^ 2) * 𝓑.s a) := by ring
    rw [hneg, hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_chart_generator_eq_signed 𝓑 i]
    simp only [map_mul, aeval_C, map_neg]
    ring
  · exact exists_grid_bounds_of_expansion 𝓑 _ _ (hW F K 𝓑.t 𝓑.m 𝓑.ω 𝓑.D (𝓑.s a) (𝓑.s b) hS.saturated_of_lift_base
      𝓑.transcendental 𝓑.hTrans4 hfin (hS.smooth a) (hS.smooth b))
  · obtain ⟨c, hc⟩ := hW F K 𝓑.t⁻¹ 𝓑.m (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) ((-(𝓑.t ^ 2)) • 𝓑.D)
      (-(𝓑.t ^ 2) * 𝓑.s a) (-(𝓑.t ^ 2) * 𝓑.s b) hS.saturated_of_lift_base hStepError (scaled_derivation_inv_eq_one 𝓑) hinf (hRegular9 a)
      (hRegular9 b)
    refine exists_inv_grid_bounds_of_expansion 𝓑 _ _ ⟨fun l i => C (-((i.1.elim (1 : F) fun _ => -1) *
      (i.2.1.elim (1 : F) fun _ => -1) * (i.2.2.elim (1 : F) fun _ => -1))) * c l i, ?_⟩
    rw [← neg_neg (𝓑.t ^ 6 * 𝓑.wronskian2 a b), ← wronskian_inv_parameter, hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [tripleProduct, inv_chart_generator_eq_signed 𝓑, map_mul, aeval_C, map_neg]
    ring

end ArithmeticResults.Curves2
