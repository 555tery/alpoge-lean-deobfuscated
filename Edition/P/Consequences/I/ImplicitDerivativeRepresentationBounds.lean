/- Reading edition
Uses implicit differentiation of a curve equation and an assumed inversion bound to
control the degree and coefficient heights of a representation of D y.
-/

module
public import P.Consequences.I.IteratedDerivativeComplexityBounds
public import P.Consequences.D.DegreeCompatibleArithmeticClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

def implicitDerivativeSizeBound (g : ℕ) : ℕ := arithmeticBound (arithmeticBound g) * arithmeticBound g * (g + 2)

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg4 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero3 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma ht_one2 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma ht_neg2 (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma ht_mul_le2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hTotalWeight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [hTotalWeight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma ht_natCast_le3 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht_zero3]
  | succ n ih =>
    have h := ht_add_le2 (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [ht_one2] at h
    push_cast
    linarith

private lemma ht_coeff_coeff_le_height (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height2 P := by
  have hnn : 0 ≤ height2 P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg4 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold height2
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => ht_nonneg4 _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg4 _) hi
    · rw [notMem_support_iff.mp hj, ht_zero3]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, ht_zero3]
    exact hnn

private lemma ht_mul_nat_cast_le {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (ht_mul_le2 _ _).trans (add_le_add hx (ht_natCast_le3 k))

end EffectiveMixedShimuraModelForm

section TranscendenceBasisAlgSize
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma degreeCompatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hAH i j).trans hH, fun j => (hB8 j).trans hH, he⟩

private lemma degreeCompatible_neg {t y f : K} {g : ℕ} {H : ℝ} (h : DegreeCompatible F t y g H f) : DegreeCompatible F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, hBAux,
    fun i j => ?_, hB8, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, ht_neg2]
    exact hAH i j
  · rw [eval₂_neg, mul_neg, he]

private lemma degree_compatible_eval {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : DegreeLe2 A g)
    (hAH : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    DegreeCompatible F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, hAH, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [ht_one2]; exact hH
  · rw [ht_zero3]; exact hH

end TranscendenceBasisAlgSize

section Differentiation
variable {F : Type} [Field F]

private def coeffwiseDerivative (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma coeff_coeffwiseDerivative (P : F[X][X]) (i : ℕ) :
    (coeffwiseDerivative P).coeff i = derivative (P.coeff i) := by
  unfold coeffwiseDerivative
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma degreeLe_coeffwiseDerivative {P : F[X][X]} {g : ℕ} (h : DegreeLe2 P g) :
    DegreeLe2 (coeffwiseDerivative P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [coeff_coeffwiseDerivative, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [coeff_coeffwiseDerivative]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma degreeLe_derivative {P : F[X][X]} {g : ℕ} (h : DegreeLe2 P g) :
    DegreeLe2 (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma derivation_eval2_eq (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (coeffwiseDerivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, coeffwiseDerivative, eval₂_finsetSum, eval₂_finsetSum, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD, map_mul, map_natCast,
    eval₂_natCast,
    smul_eq_mul, nsmul_eq_mul]
  ring

end Differentiation

section Separable
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma eval_ne_zero_of_natDegree_lt {P Q : F[X][X]} {t y : K} (hP : importedIsModel P t y)
    (hQ : Q ≠ 0) (hIndexWeightEq : Q.natDegree < P.natDegree) :
    Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  let ψ : F[X] →+* F⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self F t⟩ : F⟮t⟯)).toRingHom
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψ]
    · simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hNonzero
    apply hP.transcendental
    refine ⟨p, hNonzero, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have hRoot5 : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have hpos : 0 < finrank F⟮t⟯ K := hP.natDegree_eq ▸ hP.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hP.adjoin_eq
  have hfin : finrank F⟮t⟯ K = (minpoly F⟮t⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hle : (minpoly F⟮t⟯ y).natDegree ≤ (Q.map ψ).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y hRoot5) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem degree_compatible_derivative_y (hinv : InverseBound) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : importedIsModel P t y) (hD : D t = 1) (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) :
    DegreeCompatible F t y (implicitDerivativeSizeBound g) (implicitDerivativeSizeBound g * (1 + H)) (D y) := by
  have hCoeffBound : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (ht_coeff_coeff_le_height P i j).trans hH
  have hHNonneg : 0 ≤ H := (ht_nonneg4 _).trans (hCoeffBound 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hDerivedCoeffHeight : ∀ i j, ht (((coeffwiseDerivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_coeffwiseDerivative, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := ht_mul_nat_cast_le (hCoeffBound i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((hIndexWeightEq.2 i).trans_lt (by omega)), zero_mul, ht_zero3]
      linarith
  have hDerivativeCoeffHeight : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := ht_mul_nat_cast_le (hCoeffBound (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (hIndexWeightEq.1.trans_lt (by omega)), coeff_zero, zero_mul,
        ht_zero3]
      linarith
  have hT := degree_compatible_eval (t := t) (y := y) (degreeLe_coeffwiseDerivative hIndexWeightEq) hDerivedCoeffHeight (by linarith)
  have hY := degree_compatible_eval (t := t) (y := y) (degreeLe_derivative hIndexWeightEq) hDerivativeCoeffHeight (by linarith)
  have hProdPos : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have hDetNe5 : derivative P ≠ 0 := fun h => hProdPos (derivative_eq_zero.mp h)
  have hNonzero := eval_ne_zero_of_natDegree_lt hP hDetNe5 (natDegree_derivative_lt hProdPos)
  have hD2 : D y = -((coeffwiseDerivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := derivation_eval2_eq D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ arithmeticBound g := Nat.one_le_iff_ne_zero.mpr (by unfold arithmeticBound; positivity)
  have hgs : g ≤ arithmeticBound g := by
    unfold arithmeticBound
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hInvYBound := hinv F K P t y g (H + g) _ hP hIndexWeightEq (by linarith) hY
  have hSupport7 : (1 : ℝ) ≤ arithmeticBound g := by exact_mod_cast hs1
  have hT' := degreeCompatible_mono hT hgs (show H + g ≤ arithmeticBound g * (1 + (H + g)) by nlinarith)
  have hProdBound := (degree_compatible_add_and_mul F K t y _ _ _ _ hT' hInvYBound).2
  rw [hD2]
  have hr1 : 1 ≤ arithmeticBound (arithmeticBound g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold arithmeticBound; positivity)
  refine degreeCompatible_mono (degreeCompatible_neg hProdBound) ?_ ?_
  · unfold implicitDerivativeSizeBound
    calc arithmeticBound (arithmeticBound g) = arithmeticBound (arithmeticBound g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold implicitDerivativeSizeBound
    push_cast
    have hrAux5 : (1 : ℝ) ≤ arithmeticBound (arithmeticBound g) := by exact_mod_cast hr1
    set r : ℝ := ((arithmeticBound (arithmeticBound g) : ℕ) : ℝ)
    set s : ℝ := ((arithmeticBound g : ℕ) : ℝ)
    have hSqrtLe3 : 0 ≤ s * H := mul_nonneg (by linarith) hHNonneg
    have hSGHNonneg : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) hHNonneg
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end ArithmeticResults.Curves2
