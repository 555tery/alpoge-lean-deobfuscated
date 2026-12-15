/- Reading edition
Constructs a monic defining equation over a transcendence basis and clears denominators to
represent a finite family of field elements in common period coordinates.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2

namespace PrimitiveElementPresentation2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def HasPolynomialNumerator (ξ : Fin n → K) (t s : K) : Prop :=
  ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k),
    h ≠ 0 ∧ s * aeval ξ h = evalPolynomialAtParams ξ t S

theorem fractionValue_add (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (S + T) = evalPolynomialAtParams ξ t S + evalPolynomialAtParams ξ t T := by
  simp [evalPolynomialAtParams]

theorem fraction_value_mul (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (S * T) = evalPolynomialAtParams ξ t S * evalPolynomialAtParams ξ t T := by
  simp [evalPolynomialAtParams]

theorem fraction_value_sub (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (S - T) = evalPolynomialAtParams ξ t S - evalPolynomialAtParams ξ t T := by
  simp [evalPolynomialAtParams]

theorem fractionValue_C (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    evalPolynomialAtParams ξ t (Polynomial.C h) = aeval ξ h := by
  simp [evalPolynomialAtParams]

theorem fraction_value_X (ξ : Fin n → K) (t : K) :
    evalPolynomialAtParams ξ t (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) = t := by
  simp [evalPolynomialAtParams]

theorem HasPolynomialNumerator.add {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : HasPolynomialNumerator (k := k) ξ t s₁)
    (h₂ : HasPolynomialNumerator (k := k) ξ t s₂) : HasPolynomialNumerator (k := k) ξ t (s₁ + s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * Polynomial.C g₂ + S₂ * Polynomial.C g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [fractionValue_add, fraction_value_mul, fraction_value_mul, fractionValue_C, fractionValue_C, ← e₁, ← e₂, map_mul]
  ring

theorem HasPolynomialNumerator.mul {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : HasPolynomialNumerator (k := k) ξ t s₁)
    (h₂ : HasPolynomialNumerator (k := k) ξ t s₂) : HasPolynomialNumerator (k := k) ξ t (s₁ * s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * S₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [fraction_value_mul, ← e₁, ← e₂, map_mul]
  ring

theorem has_polynomial_numerator_self (ξ : Fin n → K) (t : K) : HasPolynomialNumerator (k := k) ξ t t :=
  ⟨Polynomial.X, 1, one_ne_zero, by rw [map_one, mul_one, fraction_value_X]⟩

theorem has_numerator_of_mem_base_adjoin {ξ : Fin n → K} (hξ : AlgebraicIndependent k ξ) (t : K) {s : K}
    (hs : s ∈ IntermediateField.adjoin k (Set.range ξ)) : HasPolynomialNumerator (k := k) ξ t s := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := hs
  by_cases hq : q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    simp [hq, evalPolynomialAtParams]
  · have hq' : aeval ξ q ≠ 0 := by
      intro h0
      apply hq
      apply algebraicIndependent_iff_injective_aeval.1 hξ
      simpa using h0
    refine ⟨Polynomial.C p, q, hq, ?_⟩
    rw [fractionValue_C]
    change aeval ξ p / aeval ξ q * aeval ξ q = aeval ξ p
    field_simp

theorem exists_primitive_element_over_transcendence [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : ArithmeticCore.V.SchemeSetting2.ImportedModel k K) :
    ∃ α : K, IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {α} = ⊤ := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have htop : IntermediateField.adjoin F (Set.range Y.x) = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, eq_top_iff,
      ← Y.auxProof]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  have hfin : FiniteDimensional F (IntermediateField.adjoin F (Set.range Y.x)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  exact Field.exists_primitive_element F K

theorem has_numerator_of_primitive_element {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) {t : K}
    (ht : IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {t} = ⊤) (s : K) :
    HasPolynomialNumerator (k := k) ξ t s := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have hs : s ∈ (IntermediateField.adjoin F {t}).toSubalgebra := by rw [ht]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic t)] at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact has_polynomial_numerator_self ξ t
  | algebraMap r => exact has_numerator_of_mem_base_adjoin hξ.1 t r.2
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem exists_monic_primitive_presentation [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : ArithmeticCore.V.SchemeSetting2.ImportedModel k K) :
    ∃ (t : K) (P : Polynomial (MvPolynomial (Fin n) k)), P.Monic ∧ 0 < P.natDegree ∧
      (∀ S, evalPolynomialAtParams ξ t S = 0 ↔ P ∣ S) ∧ ∀ s, HasPolynomialNumerator (k := k) ξ t s := by
  obtain ⟨α, hα⟩ := exists_primitive_element_over_transcendence hξ Y
  let : Algebra (MvPolynomial (Fin n) k) K := (aeval ξ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) :=
    algebraicIndependent_iff_injective_aeval.1 hξ.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) K :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hξ.1.aevalEquiv (RingEquiv.refl K)
      (RingHom.ext fun _ => rfl)).1 (hξ.isAlgebraic (R := k))
  obtain ⟨y, hy, hint⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) k) α).exists_integral_multiple
  have ht : y • α = aeval ξ y * α := Algebra.smul_def y α
  have point_count_hypotheses_is_formula : aeval ξ y ∈ IntermediateField.adjoin k (Set.range ξ) := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨y, rfl⟩
  have hy' : aeval ξ y ≠ 0 := fun h0 => hy (hinj (by rw [map_zero]; exact h0))
  have hgen :
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {y • α} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hαt : (aeval ξ y)⁻¹ * (y • α) = α := by rw [ht]; field_simp
    have hmem : (aeval ξ y)⁻¹ * (y • α) ∈
        IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {y • α} :=
      mul_mem (inv_mem (IntermediateField.algebraMap_mem _
        (⟨aeval ξ y, point_count_hypotheses_is_formula⟩ : IntermediateField.adjoin k (Set.range ξ))))
        (IntermediateField.mem_adjoin_simple_self _ _)
    rwa [hαt] at hmem
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  refine ⟨y • α, minpoly _ (y • α), minpoly.monic hint, minpoly.natDegree_pos hint,
    fun S => ⟨fun h => minpoly.isIntegrallyClosed_dvd hint h, ?_⟩,
    has_numerator_of_primitive_element hξ hgen⟩
  rintro ⟨Q, rfl⟩
  change Polynomial.aeval (y • α) (minpoly _ (y • α) * Q) = 0
  rw [map_mul, minpoly.aeval, zero_mul]

end PrimitiveElementPresentation2

open PrimitiveElementPresentation2 in
theorem exists_common_period_representation : ExistsPeriodRepresentationWithDenominator := by
  intro k K ι _ _ _ _ _ n ξ u hY hξ
  classical
  obtain ⟨Y⟩ := hY
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, P, hPm, hPdeg, hdvd, hRatioBound⟩ := exists_monic_primitive_presentation hξ Y
  have := Fintype.ofFinite ι
  have hP' : evalPolynomialAtParams ξ t (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have hd := (hdvd _).1 h0
    have hNonzero : Polynomial.derivative P ≠ 0 := fun h => by
      have := Polynomial.derivative_eq_zero.1 h
      omega
    have h1 := Polynomial.natDegree_le_of_dvd hd hNonzero
    have h2 := Polynomial.natDegree_derivative_lt (p := P) (by omega)
    omega
  obtain ⟨S₀, h₀, hh₀, e₀⟩ := hRatioBound (evalPolynomialAtParams ξ t (Polynomial.derivative P))⁻¹
  obtain ⟨Q, hQ⟩ := (hdvd (S₀ * Polynomial.derivative P - Polynomial.C h₀)).1 (by
    rw [fraction_value_sub, fraction_value_mul, fractionValue_C, ← e₀]
    field_simp
    ring)
  choose S h hh e using fun i => hRatioBound (u i)
  set Δ := h₀ * ∏ i, h i with hDeltaDef2
  have hΔ : Δ ≠ 0 := mul_ne_zero hh₀ (Finset.prod_ne_zero_iff.2 fun i _ => hh i)
  set a := -(Q * Polynomial.C (∏ i, h i))
  set b := S₀ * Polynomial.C (∏ i, h i)
  have hBezout : a * P + b * Polynomial.derivative P = Polynomial.C Δ := by
    rw [hDeltaDef2, Polynomial.C_mul]
    linear_combination (Polynomial.C (∏ i, h i)) * hQ
  have inj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap k ℂ)) :=
    MvPolynomial.map_injective _ (algebraMap k ℂ).injective
  let Z : PeriodRepresentation n :=
    { eqn := complexifyPolynomial P
      additional_joint_input_proof := MvPolynomial.map (algebraMap k ℂ) Δ
      monic := hPm.map _
      degree_pos := by rw [complexifyPolynomial, hPm.natDegree_map]; exact hPdeg
      hDisc7 := fun h0 => hΔ (inj (by rw [h0, map_zero]))
      hBezout4 := ⟨a.map (MvPolynomial.map (algebraMap k ℂ)),
        b.map (MvPolynomial.map (algebraMap k ℂ)), by
          rw [complexifyPolynomial, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
            ← Polynomial.map_add, hBezout, Polynomial.map_C]⟩ }
  refine ⟨t, Δ, Z, ⟨rfl, ⟨P, rfl, ⟨_, _, hBezout⟩, hdvd⟩, hRatioBound⟩, fun i => ?_⟩
  refine ⟨Polynomial.C (h₀ * ∏ j ∈ Finset.univ.erase i, h j) * S i, ?_⟩
  rw [fraction_value_mul, fractionValue_C, ← e i, hDeltaDef2,
    ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
  simp only [map_mul]
  ring

end ArithmeticCore.Hyperbolic2
