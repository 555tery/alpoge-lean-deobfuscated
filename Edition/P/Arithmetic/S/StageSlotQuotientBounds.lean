/- Reading edition
Builds monotone prefix sums of bound functions and basic smallness facts for constants,
variables and coordinates, then shows every slot value of an elimination tree is a nonzero
small quotient.
-/

module
public import P.Arithmetic.E.EliminationTreeFrameworkStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial IntermediateField

namespace SlotSmallness

def prefixSum (G : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), G i

theorem prefixSum_monotone (G : ℕ → ℕ) : Monotone (prefixSum G) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem le_prefixSum (G : ℕ → ℕ) (b : ℕ) : G b ≤ prefixSum G b :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)

def slotSizeBound (F V : ℕ → ℕ) (b : ℕ) : ℕ :=
  F (F (V b + 2 * b + 2) + (V b + 2 * b + 2)) + (F (V b + 2 * b + 2) + (V b + 2 * b + 2))

theorem coeff_l1_norm_C3 {σ : Type} (c : ℤ) : coeffNatAbsSum5 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold coeffNatAbsSum5
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem small_one {X : ℕ} {σ : Type} : Small2 X 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, coeff_l1_norm_C3]
  simp

theorem small_X5 {X : ℕ} (hX : 2 ≤ X) {σ : Type} (i : σ) : Small2 X 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X], ?_⟩
  unfold coeffNatAbsSum5
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using (by omega : 1 ≤ X)

theorem small_C_of_nat_abs_le {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : Small2 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [coeff_l1_norm_C3]; exact h⟩

theorem small_mono24 (hSC : SmallPolynomialProperties) {X a b : ℕ} (hX : 2 ≤ X) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : Small2 X a P) (hab : a ≤ b) : Small2 X b P :=
  (hSC σ X a b P P hX).1 h hab

theorem small_prod_vars (hSC : SmallPolynomialProperties) {X : ℕ} (hX : 2 ≤ X) {σ : Type} :
    ∀ (n : ℕ) (f : Fin n → σ), Small2 X n (∏ i, (MvPolynomial.X (f i) : MvPolynomial σ ℤ))
  | 0, f => by simpa using small_one (σ := σ) (X := X)
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have h := (hSC σ X 1 n _ _ hX).2.2.2.1 (small_X5 hX (f 0)) (small_prod_vars hSC hX n fun i => f i.succ)
    rwa [Nat.add_comm 1 n] at h

theorem integral_size_one {X s : ℕ} (hX : 2 ≤ X) (n : ℕ) : HasComplexGrowthBound X n (1 : IntegralFunctionRing s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem has_small_quotient_mono (hHC : ComplexGrowthBoundProperties) {X a n s : ℕ} {K : IntermediateFunctionField s} {f : K} (hX : 2 ≤ X) (h : HasBoundedFractionRepresentation X a f)
    (han : a ≤ n) : HasBoundedFractionRepresentation X n f := by
  obtain ⟨y, z, hy, hz, hyPolar, sz, hZero, e⟩ := h
  exact ⟨y, z, hy, hz, (hHC s X a n y y hX).1 hyPolar han, (hHC s X a n z z hX).1 sz han, hZero, e⟩

theorem has_small_quotient_one {X n s : ℕ} {K : IntermediateFunctionField s} (hX : 2 ≤ X) : HasBoundedFractionRepresentation X n (1 : K) :=
  ⟨1, 1, by simpa using one_mem K, by simpa using one_mem K, integral_size_one hX n, integral_size_one hX n, one_ne_zero,
    by simp⟩

theorem nonzeroOrOne_ne_zero {K : Type} [Field K] (a : K) : nonzeroOrOne a ≠ 0 := by
  unfold nonzeroOrOne
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem hasSmallQuotient_nonzeroOrOne {X n s : ℕ} {K : IntermediateFunctionField s} (hX : 2 ≤ X) {a : K} (h : HasBoundedFractionRepresentation X n a) : HasBoundedFractionRepresentation X n (nonzeroOrOne a) := by
  unfold nonzeroOrOne
  split_ifs
  · exact has_small_quotient_one hX
  · exact h

theorem coordVar_ne_zero_and_small (hHC : ComplexGrowthBoundProperties) {X s : ℕ} (hX : 2 ≤ X) (K : IntermediateFunctionField s) (i : Fin s) :
    coordinateVariable2 K i ≠ 0 ∧ HasBoundedFractionRepresentation X 1 (coordinateVariable2 K i) := by
  have hcoe : ((integralClosureInclusion (MvPolynomial.X i) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
      algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨(map_ne_zero_iff _ (algebraMap (RationalFunctionField4 s) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (IntegerPolynomialRing s) (RationalFunctionField4 s))).mpr (X_ne_zero i)),
    integralClosureInclusion (MvPolynomial.X i), 1, ?_, by simpa using one_mem K,
    (hHC s X 1 1 0 0 hX).2.2.2.2.1 _ (small_X5 hX i), integral_size_one hX 1, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

theorem isIntegral_frac_theta {s : ℕ} (Θ : IntegralFunctionRing s) : IsIntegral (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s) :=
  IsIntegral.tower_top (A := RationalFunctionField4 s) (Θ.2 : IsIntegral (IntegerPolynomialRing s) (Θ : FunctionFieldAlgebraicClosure s))

theorem finiteDimensional_thetaField {s : ℕ} (Θ : IntegralFunctionRing s) : FiniteDimensional (RationalFunctionField4 s) (ThetaField Θ) :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_frac_theta Θ)

theorem finrank_thetaField_le {s : ℕ} (Θ : IntegralFunctionRing s) :
    Module.finrank (RationalFunctionField4 s) (ThetaField Θ) ≤ (minpoly (IntegerPolynomialRing s) Θ).natDegree := by
  have hΘ : IsIntegral (IntegerPolynomialRing s) Θ := integralClosure.isIntegral Θ
  have hm := minpoly.monic hΘ
  rw [IntermediateField.adjoin.finrank (isIntegral_frac_theta Θ)]
  have h0 : Polynomial.aeval (Θ : FunctionFieldAlgebraicClosure s) ((minpoly (IntegerPolynomialRing s) Θ).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h := Polynomial.aeval_algHom_apply (IntegralFunctionRing s).val Θ (minpoly (IntegerPolynomialRing s) Θ)
    rw [minpoly.aeval, map_zero] at h
    exact h
  calc (minpoly (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s)).natDegree
      ≤ ((minpoly (IntegerPolynomialRing s) Θ).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) (hm.map _).ne_zero
    _ = (minpoly (IntegerPolynomialRing s) Θ).natDegree := hm.natDegree_map _

theorem stage_slot_small_of_bounds (hSC : SmallPolynomialProperties) (hHC : ComplexGrowthBoundProperties) {F V : ℕ → ℕ}
    (hF : BoundedFractionOperations F) (hV : FrameValuesSmall V) (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ)
    (𝔽 : IntegralSpecializationData X b₀ s d t c) (𝒟 : CoordinateDerivations (ThetaField 𝔽.Θ)) (S : Finset (Frame d s))
    (𝒯 : EliminationTree 𝒟 (frameValue 𝔽.rootOfUnity2 𝔽.conj) X b₁ S) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b)
    (hs : s ≤ b) (hd : d ≤ b) (hc : ∀ i, c i ≠ 0 ∧ c i ≠ 1) (φ : FrameLabel d s S) :
    𝒯.frameLabelValue φ ≠ 0 ∧ HasBoundedFractionRepresentation X (slotSizeBound F V b) (𝒯.frameLabelValue φ) := by
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = V b + 2 * b + 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = F B₀ + B₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = F B₁ + B₁ := ⟨_, rfl⟩
  have hfi : slotSizeBound F V b = B₂ := by rw [slotSizeBound, ← hB₀, ← hB₁, ← hB₂]
  rw [hfi]
  haveI : FiniteDimensional (RationalFunctionField4 s) (ThetaField 𝔽.Θ) := finiteDimensional_thetaField 𝔽.Θ
  have hrank : ∀ n, b ≤ n → Module.finrank (RationalFunctionField4 s) (ThetaField 𝔽.Θ) ≤ n := fun n hn =>
    (finrank_thetaField_le 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hn))
  have hFAuxiliary := fun n (hn : b ≤ n) => hF X n s (ThetaField 𝔽.Θ) 𝒟 hX (hs.trans hn) (hrank n hn)
  have hBLeB0 : b ≤ B₀ := by omega
  have hBLeB1 : b ≤ B₁ := by omega
  have hBLeB2 : b ≤ B₂ := by omega
  have hFB0Le : F B₀ ≤ B₁ := by omega
  have hFB1Le : F B₁ ≤ B₂ := by omega
  have hChiG0 : 𝔽.χ (𝔽.g₀ : IntegralFunctionRing s) = (𝔽.g₀ : ℂ) := map_intCast 𝔽.χ 𝔽.g₀
  have hg0 : (𝔽.g₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr 𝔽.hg.1
  have hgAux3 : (𝔽.g₀ : IntegralFunctionRing s) ≠ 0 := fun h => hg0 (by rw [← hChiG0, h, map_zero])
  have hgAux6 : ((𝔽.g₀ : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) = (𝔽.g₀ : FunctionFieldAlgebraicClosure s) := map_intCast (IntegralFunctionRing s).val 𝔽.g₀
  have hG0NeZero : (𝔽.g₀ : FunctionFieldAlgebraicClosure s) ≠ 0 := by
    intro h
    apply hgAux3
    apply Subtype.ext
    rw [hgAux6, h]
    rfl
  have hConjEq5 : ∀ i, ((𝔽.conj i : ThetaField 𝔽.Θ) : FunctionFieldAlgebraicClosure s) = (𝔽.y i : FunctionFieldAlgebraicClosure s) / (𝔽.g₀ : FunctionFieldAlgebraicClosure s) := by
    intro i
    show (ThetaField 𝔽.Θ).val (⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : ThetaField 𝔽.Θ)) = _
    rw [map_div₀, map_intCast]
    rfl
  have hx0 : ∀ i, 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : FunctionFieldAlgebraicClosure s) / 𝔽.g₀ = 0 := by
      rw [← hConjEq5]
      exact congrArg Subtype.val h
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · have h3 : 𝔽.y i = 0 := Subtype.ext h1
      have h2 := (𝔽.hy i).2.2
      rw [h3, map_zero] at h2
      exact (hc i).1 ((mul_eq_zero.mp h2.symm).resolve_left hg0)
    · exact hG0NeZero h1
  have hx1 : ∀ i, 1 - 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : FunctionFieldAlgebraicClosure s) / 𝔽.g₀ = 1 := by
      rw [← hConjEq5]
      exact congrArg Subtype.val (sub_eq_zero.mp h).symm
    rw [div_eq_one_iff_eq hG0NeZero] at h1
    have h3 : 𝔽.y i = (𝔽.g₀ : IntegralFunctionRing s) := Subtype.ext (h1.trans hgAux6.symm)
    have h2 := (𝔽.hy i).2.2
    rw [h3, hChiG0] at h2
    exact (hc i).2 (mul_left_cancel₀ hg0 (h2.symm.trans (mul_one _).symm))
  have hG0Size : HasComplexGrowthBound X b₀ (𝔽.g₀ : IntegralFunctionRing s) := by
    have h := (hHC s X b₀ b₀ 0 0 hX).2.2.2.2.1 (C 𝔽.g₀) (small_C_of_nat_abs_le 𝔽.hg.2)
    rwa [eq_intCast C, map_intCast] at h
  have hConjSmall : ∀ i, HasBoundedFractionRepresentation X B₀ (𝔽.conj i) := fun i => has_small_quotient_mono hHC hX
    ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hgAux6]; exact intCast_mem _ _, (𝔽.hy i).2.1, hG0Size, hgAux3,
      by rw [hConjEq5, hgAux6, div_mul_cancel₀ _ hG0NeZero]⟩ (by omega)
  have hZetaProperty : HasComplexGrowthBound X 0 𝔽.ζ := by
    intro χ' r _ _
    have hPowBound8 : ‖χ' 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    rw [pow_zero]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).mp hPowBound8)
  have hZetaSpec8 : HasBoundedFractionRepresentation X 0 𝔽.rootOfUnity2 :=
    ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simpa using one_mem (ThetaField 𝔽.Θ), hZetaProperty, integral_size_one hX 0, one_ne_zero, by
      rw [OneMemClass.coe_one, mul_one]
      rfl⟩
  have hZeta : 𝔽.rootOfUnity2 ≠ 0 := by
    intro h
    have h1 : (𝔽.ζ : FunctionFieldAlgebraicClosure s) = 0 := congrArg Subtype.val h
    have h2 : 𝔽.ζ = 0 := Subtype.ext h1
    have h3 := 𝔽.hζ.2.1
    rw [h2, zero_pow (Nat.factorial_ne_zero d)] at h3
    exact zero_ne_one h3
  have hCoord : ∀ j, coordinateVariable2 (ThetaField 𝔽.Θ) j ≠ 0 ∧ HasBoundedFractionRepresentation X B₀ (coordinateVariable2 (ThetaField 𝔽.Θ) j) := fun j =>
    ⟨(coordVar_ne_zero_and_small hHC hX _ j).1, has_small_quotient_mono hHC hX (coordVar_ne_zero_and_small hHC hX _ j).2 (by omega)⟩
  have hVal2 : ∀ a : OrbitIndex d, frameValue 𝔽.rootOfUnity2 𝔽.conj a ≠ 0 ∧ HasBoundedFractionRepresentation X B₀ (frameValue 𝔽.rootOfUnity2 𝔽.conj a) :=
    fun a => ⟨nonzeroOrOne_ne_zero _, has_small_quotient_mono hHC hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).1 (by omega)⟩
  have hbase : ∀ a : OrbitIndex d, nonzeroOrOne (a.base_proof 𝔽.rootOfUnity2 𝔽.conj) ≠ 0 ∧ HasBoundedFractionRepresentation X B₀ (nonzeroOrOne (a.base_proof 𝔽.rootOfUnity2 𝔽.conj)) :=
    fun a => ⟨nonzeroOrOne_ne_zero _, has_small_quotient_mono hHC hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).2 (by omega)⟩
  have hframe : ∀ (β : Fin s → Option (OrbitIndex d)) (i : Fin s),
      cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i ≠ 0 ∧ HasBoundedFractionRepresentation X B₀ (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i) := by
    intro β i
    unfold cellEvaluation
    cases β i with
    | none => exact hCoord i
    | some a => exact hVal2 a
  have hHouse : ∀ (β : Fin s → Option (OrbitIndex d)) (j : Fin s) (o : Option (Fin s)),
      HasBoundedFractionRepresentation X B₀ (extendedCellEval (frameValue 𝔽.rootOfUnity2 𝔽.conj) β j o) := by
    intro β j o
    cases o with
    | none => exact (hCoord j).2
    | some i => exact (hframe β i).2
  have hDerivSmall : ∀ (β : S) (o : Option (Fin s)), Small2 X B₀ (pderiv o (𝒯.P β)) := fun β o =>
    small_mono24 hSC hX ((hSC _ X b₁ b₁ (𝒯.P β) (𝒯.P β) hX).2.2.2.2.1 o (𝒯.det_ne_zero2 β).2) (by omega)
  have hpd : ∀ (β : S) (o : Option (Fin s)), HasBoundedFractionRepresentation X B₂
      (nonzeroOrOne (aeval (extendedCellEval (frameValue 𝔽.rootOfUnity2 𝔽.conj) (β : Fin s → Option (OrbitIndex d)) (𝒯.pos β))
        (pderiv o (𝒯.P β)))⁻¹) := by
    intro β o
    have hE := (hFAuxiliary B₀ hBLeB0).2.2 (Option (Fin s)) (extendedCellEval (frameValue 𝔽.rootOfUnity2 𝔽.conj) β (𝒯.pos β))
      (pderiv o (𝒯.P β)) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (hHouse β (𝒯.pos β))
      (hDerivSmall β o)
    exact has_small_quotient_mono hHC hX (hasSmallQuotient_nonzeroOrOne hX ((hFAuxiliary B₁ hBLeB1).1 _ (has_small_quotient_mono hHC hX hE hFB0Le)).1) (by omega)
  have hderiv : ∀ i j, HasBoundedFractionRepresentation X B₂ (nonzeroOrOne (𝒟.D j (𝔽.conj i))) := fun i j =>
    has_small_quotient_mono hHC hX (hasSmallQuotient_nonzeroOrOne hX (((hFAuxiliary B₀ hBLeB0).1 _ (hConjSmall i)).2 j)) (by omega)
  have hsub : ∀ i, HasBoundedFractionRepresentation X B₂ (1 - 𝔽.conj i) := by
    intro i
    have hP : Small2 X B₀ (1 + -MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      small_mono24 hSC hX ((hSC (Fin 1) X 0 1 1 (-MvPolynomial.X 0) hX).2.2.1 small_one
        ((hSC (Fin 1) X 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0) hX).2.1 (small_X5 hX 0))) (by omega)
    have h := (hFAuxiliary B₀ hBLeB0).2.2 (Fin 1) (fun _ => 𝔽.conj i) _ (by rw [Fintype.card_fin]; omega)
      (fun _ => hConjSmall i) hP
    rw [map_add, map_one, map_neg, aeval_X, ← sub_eq_add_neg] at h
    exact has_small_quotient_mono hHC hX h (by omega)
  have hSplitAux4 : ∀ β : S,
      (∏ i, cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i) / 𝒟.det (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β) ≠ 0 ∧
      HasBoundedFractionRepresentation X B₂ ((∏ i, cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i) /
        𝒟.det (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β)) := by
    intro β
    have hP : (∏ i, cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i) =
        aeval (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β) (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℤ)) := by
      rw [map_prod]
      simp only [aeval_X]
    have hProdBound : HasBoundedFractionRepresentation X (F B₀) (∏ i, cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i) := by
      rw [hP]
      exact (hFAuxiliary B₀ hBLeB0).2.2 (Fin s) _ _ (by rw [Fintype.card_fin]; omega) (fun i => (hframe β i).2)
        (small_mono24 hSC hX (small_prod_vars hSC hX s id) (by omega))
    have hDetAux4 : HasBoundedFractionRepresentation X (F B₀) (𝒟.det (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β)) :=
      (hFAuxiliary B₀ hBLeB0).2.1 _ (fun a => (hframe β a).2)
    have hinv : HasBoundedFractionRepresentation X B₁ (𝒟.det (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β))⁻¹ :=
      ((hFAuxiliary B₁ hBLeB1).1 _ (has_small_quotient_mono hHC hX hDetAux4 hFB0Le)).1
    have hProdSmall : Small2 X B₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :=
      small_mono24 hSC hX ((hSC (Fin 2) X 1 1 _ _ hX).2.2.2.1 (small_X5 hX 0) (small_X5 hX 1)) (by omega)
    have hq : (∏ i, cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i) / 𝒟.det (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β) =
        aeval ![∏ i, cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β i, (𝒟.det (cellEvaluation (frameValue 𝔽.rootOfUnity2 𝔽.conj) β))⁻¹]
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [div_eq_mul_inv]
    refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hframe β i).1) (𝒯.det_ne_zero2 β).1, ?_⟩
    rw [hq]
    refine has_small_quotient_mono hHC hX ((hFAuxiliary B₁ hBLeB1).2.2 (Fin 2) _ _ (by rw [Fintype.card_fin]; omega) ?_ hProdSmall) hFB1Le
    intro i
    fin_cases i
    · exact has_small_quotient_mono hHC hX hProdBound hFB0Le
    · exact hinv
  have hMainBound : ∀ ψ, 𝒯.frameLabelValue (false, ψ) ≠ 0 ∧ HasBoundedFractionRepresentation X B₂ (𝒯.frameLabelValue (false, ψ)) := by
    rintro (j | a | a | ⟨i, _ | _⟩ | ⟨i, j⟩ | ⟨⟩ | ⟨β, k⟩)
    · exact ⟨(hCoord j).1, has_small_quotient_mono hHC hX (hCoord j).2 (by omega)⟩
    · exact ⟨(hVal2 a).1, has_small_quotient_mono hHC hX (hVal2 a).2 (by omega)⟩
    · exact ⟨(hbase a).1, has_small_quotient_mono hHC hX (hbase a).2 (by omega)⟩
    · exact ⟨hx0 i, has_small_quotient_mono hHC hX (hConjSmall i) (by omega)⟩
    · exact ⟨hx1 i, hsub i⟩
    · exact ⟨nonzeroOrOne_ne_zero _, hderiv i j⟩
    · exact ⟨hZeta, has_small_quotient_mono hHC hX hZetaSpec8 (Nat.zero_le _)⟩
    · simp only [EliminationTree.frameLabelValue, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact ⟨nonzeroOrOne_ne_zero _, hpd β none⟩
      · exact ⟨nonzeroOrOne_ne_zero _, hpd β (some (𝒯.pos β))⟩
      · exact hSplitAux4 β
  obtain ⟨e, ψ⟩ := φ
  cases e
  · exact hMainBound ψ
  · have h : 𝒯.frameLabelValue (true, ψ) = (𝒯.frameLabelValue (false, ψ))⁻¹ := rfl
    rw [h]
    exact ⟨inv_ne_zero (hMainBound ψ).1, ((hFAuxiliary B₂ hBLeB2).1 _ (hMainBound ψ).2).1⟩

end SlotSmallness

open SlotSmallness in
theorem slot_smallness_reduction : SlotSmallnessReduction := by
  rintro hSC hHC ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨slotSizeBound (prefixSum G₁) (prefixSum G₂), fun G _ hle => ?_⟩
  have hF := hG₁ _ (prefixSum_monotone G₁) (le_prefixSum G₁)
  have hV := hG₂ _ (prefixSum_monotone G₂) (le_prefixSum G₂)
  intro X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h0, hfr⟩ := stage_slot_small_of_bounds hSC hHC hF hV X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h0, has_small_quotient_mono hHC hX hfr (hle b)⟩

end ArithmeticCore.UniformSelection.PolyNorms
