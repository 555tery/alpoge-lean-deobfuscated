/- Reading edition
Combines valuation extension identities, a Jacobian calculation near a branch fiber and
logarithmic expansions to establish regularity of the cubic cover differential.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace CubicCoverRegularityReduction

section Bounds9
variable {K L : Type} [Field K] [Field L]

theorem valuation_lt_one_iff_zero_or_inv (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem valuation_eq_one_iff_mem_not_lt (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem valuation_map_lt_one_iff (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [valuation_lt_one_iff_zero_or_inv, valuation_lt_one_iff_zero_or_inv, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_map_eq_one_iff (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [valuation_eq_one_iff_mem_not_lt, valuation_eq_one_iff_mem_not_lt, valuation_map_lt_one_iff h, ← h, ValuationSubring.mem_comap]

theorem ne_top_of_comap_ne_top (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem valuation_sub_lt_one2 {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem valuation_mul_lt_one_of_mem_left2 {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem root_mem_valuation_subring_of_monic2 (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end Bounds9

section FieldEmbeddings
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem mem_of_grid_boundary {z : K} (hz : HasTranscendentalResidue2 O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem ratCast_mem_of_grid_boundary {z : K} (hz : HasTranscendentalResidue2 O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem grid_boundary_of_map {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : HasTranscendentalResidue2 O' (g x)) : HasTranscendentalResidue2 O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    valuation_map_eq_one_iff h] at this

def valuationRatSubalgebra (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem aevalAeval_algHom_apply {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : BivariateRatPolynomial) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : BivariateRatPolynomial →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem aeval_rat_mem_valuation_subring2 (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (valuationRatSubalgebra O hq).val (aeval (⟨x, hx⟩ : valuationRatSubalgebra O hq) p) :=
    aeval_algHom_apply (valuationRatSubalgebra O hq).val (⟨x, hx⟩ : valuationRatSubalgebra O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : valuationRatSubalgebra O hq) p).2

theorem eval_polynomial_mem_valuation_subring (P : TwoVariableDifferentialCoordinates K) (hq : ∀ q : ℚ,
    (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : BivariateRatPolynomial) :
    P.evalPolynomial G ∈ O := by
  have h : P.evalPolynomial G =
      (valuationRatSubalgebra O hq).val (aevalAeval (⟨P.x, hx⟩ : valuationRatSubalgebra O hq) ⟨P.y, hy⟩ G) :=
    aevalAeval_algHom_apply (valuationRatSubalgebra O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : valuationRatSubalgebra O hq) ⟨P.y, hy⟩ G).2

theorem eval_eq_map_of_coordinates {P : TwoVariableDifferentialCoordinates K} {P' : TwoVariableDifferentialCoordinates L}
    (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : BivariateRatPolynomial) : P'.evalPolynomial G = g (P.evalPolynomial G) := by
  rw [TwoVariableDifferentialCoordinates.evalPolynomial, TwoVariableDifferentialCoordinates.evalPolynomial, hx, hy]
  exact aevalAeval_algHom_apply g.toRatAlgHom P.x P.y G

theorem aevalAeval_monomial (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : BivariateRatPolynomial) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem eval_sub_rat_constant (P : TwoVariableDifferentialCoordinates K) (f : BivariateRatPolynomial) (q :
    ℚ) : P.evalPolynomial (f - C (C q)) = P.evalPolynomial f - q := by
  rw [TwoVariableDifferentialCoordinates.evalPolynomial, TwoVariableDifferentialCoordinates.evalPolynomial,
      map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem eval_eq_eval_map_aeval (P : TwoVariableDifferentialCoordinates K) (f : BivariateRatPolynomial) :
    P.evalPolynomial f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [TwoVariableDifferentialCoordinates.evalPolynomial] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [TwoVariableDifferentialCoordinates.evalPolynomial, aevalAeval_monomial, Polynomial.map_monomial, eval_monomial]
    rfl

theorem derivation_ratCast_eq_zero (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem second_derivation_eval (P : TwoVariableDifferentialCoordinates K) (G : BivariateRatPolynomial) :
    P.D₂ (P.evalPolynomial G) = P.evalPolynomial (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [TwoVariableDifferentialCoordinates.evalPolynomial] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [TwoVariableDifferentialCoordinates.evalPolynomial, TwoVariableDifferentialCoordinates.evalPolynomial,
        derivative_monomial, aevalAeval_monomial, aevalAeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem monic_sub_rat_constant {f : BivariateRatPolynomial} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end FieldEmbeddings

section SaturatedFiltration
variable {K : Type} [Field K] [CharZero K]

theorem cubic_cover_derivative_unit_and_jacobian (hS : MonicSmoothDerivativeBezout) (P :
    TwoVariableDifferentialCoordinates K) (O : ValuationSubring K) (f : BivariateRatPolynomial) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (hOff2 : IsSmoothPlaneCurve (f - C (C a)))
    (hx : HasTranscendentalResidue2 O P.x) (hG : O.valuation (P.evalPolynomial f - a) < 1) (h0 : P.evalPolynomial f - a ≠ 0)
    (hs : s ^ 3 * (P.evalPolynomial f - b) = P.evalPolynomial f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.evalPolynomial (derivative f) ≠ 0 ∧ (P.evalPolynomial (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.jacobian4 P.x s = P.evalPolynomial (derivative f) * (a - b) / (3 * s ^ 2 * (P.evalPolynomial f - b) ^ 2) := by
  have hq := ratCast_mem_of_grid_boundary hx
  have hXIntegral := mem_of_grid_boundary hx
  have hSubMem8 : P.evalPolynomial f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have hfLocal : P.evalPolynomial f ∈ O := by simpa using add_mem hSubMem8 (hq a)
  have hY5 : P.y ∈ O := by
    refine root_mem_valuation_subring_of_monic2 (f.map (aeval P.x).toRingHom - C (P.evalPolynomial f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (aeval_rat_mem_valuation_subring2 hq hXIntegral _) hfLocal
      · rw [sub_zero]
        exact aeval_rat_mem_valuation_subring2 hq hXIntegral _
    · rw [eval_sub, eval_C, ← eval_eq_eval_map_aeval, sub_self]
  have hValSub4 : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have hCoeffBound2 : P.evalPolynomial f - b ≠ 0 ∧ (P.evalPolynomial f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.evalPolynomial f - b) < 1 := fun h => by
      have h2 := valuation_sub_lt_one2 h hG
      rw [show P.evalPolynomial f - b - (P.evalPolynomial f - a) = (a : K) - b by ring, hValSub4] at h2
      exact lt_irrefl _ h2
    rw [valuation_lt_one_iff_zero_or_inv, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have hsMem : s ∈ O := by
    refine root_mem_valuation_subring_of_monic2 (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.evalPolynomial f - a) * (P.evalPolynomial f - b)⁻¹ by rw [← hs]; field_simp [hCoeffBound2.1]]
        exact mul_mem hSubMem8 hCoeffBound2.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (monic_sub_rat_constant hf hd a) hOff2
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.evalPolynomial hpq
  rw [show P.evalPolynomial (p * (f - C (C a)) + q * derivative f) =
      P.evalPolynomial p * P.evalPolynomial (f - C (C a)) + P.evalPolynomial q * P.evalPolynomial (derivative f) by
        simp only [TwoVariableDifferentialCoordinates.evalPolynomial, map_add, map_mul],
    eval_sub_rat_constant, show P.evalPolynomial (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.evalPolynomial (derivative f) ≠ 0 ∧ (P.evalPolynomial (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.evalPolynomial (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem_left2 (eval_polynomial_mem_valuation_subring
          P hq hXIntegral hY5 p) hG)
        (valuation_mul_lt_one_of_mem_left2 (eval_polynomial_mem_valuation_subring P hq hXIntegral hY5 q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [valuation_lt_one_iff_zero_or_inv, not_or, not_not] at this
    exact this
  refine ⟨hY5, hsMem, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, second_derivation_eval, derivation_ratCast_eq_zero, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [TwoVariableDifferentialCoordinates.jacobian4, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ hCoeffBound2.1))]
  norm_num at hD
  linear_combination (P.evalPolynomial f - b) * hD - P.evalPolynomial (derivative f) * hs

end SaturatedFiltration

theorem cubic_cover_regular_of_expansions (hS : MonicSmoothDerivativeBezout) (hF : Frame) (hV :
    VerticalLogJacobianExpansion) (hH : HorizontalLogJacobianExpansion) : CubicCoverRegularity := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa hsb h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.evalPolynomial f - a = 0 ∨ P.evalPolynomial f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, hNonneg6⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := ratCast_mem_of_grid_boundary hO.2.choose_spec
  have hA : P.evalPolynomial (A₁ * A₂ * B) = P.evalPolynomial A₁ * P.evalPolynomial A₂ *
      P.evalPolynomial B := by simp only [TwoVariableDifferentialCoordinates.evalPolynomial, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : HasTranscendentalResidue2 O P.x ∧ O.valuation (P.evalPolynomial f - a) < 1
  · obtain ⟨hy, hsMem, hfy, hFactor26, hs0, hj⟩ := cubic_cover_derivative_unit_and_jacobian hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have hXIntegral := mem_of_grid_boundary c1.1
    refine ⟨P.x, hXIntegral, s, hsMem, 27 * P.evalPolynomial (A₁ * A₂ * B) * (P.evalPolynomial f - b) ^ 3 *
      (P.evalPolynomial (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (eval_polynomial_mem_valuation_subring P hq hXIntegral hy _))
        (pow_mem (sub_mem (eval_polynomial_mem_valuation_subring P hq hXIntegral hy _) (hq b)) _))
            (pow_mem hFactor26 _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : HasTranscendentalResidue2 O P.x ∧ O.valuation (P.evalPolynomial f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.evalPolynomial f - a) = P.evalPolynomial f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, htMemO, hfy, hFactor26, hPos12, hj⟩ :=
      cubic_cover_derivative_unit_and_jacobian hS P O f b a s⁻¹ hf hd hab.symm hsb c2.1 c2.2 hNonneg6 hs'
    have hXIntegral := mem_of_grid_boundary c2.1
    refine ⟨P.x, hXIntegral, s⁻¹, htMemO, 27 * P.evalPolynomial (A₁ * A₂ * B) * (P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b) *
      (P.evalPolynomial (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have hfa2 := sub_mem (eval_polynomial_mem_valuation_subring P hq hXIntegral hy f) (hq a)
      have hfb := sub_mem (eval_polynomial_mem_valuation_subring P hq hXIntegral hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (eval_polynomial_mem_valuation_subring P hq hXIntegral hy _))
        (pow_mem hfa2 _)) hfb) (pow_mem hFactor26 _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, hWitness, P', O', hx', hy', hc, hFApplied⟩ := hF K P O hK hO
  have hermitian_pairing_neg_left : ∀ g, P'.evalPolynomial g = algebraMap K _ (P.evalPolynomial g) :=
      eval_eq_map_of_coordinates (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : BivariateRatPolynomial), IsSmoothPlaneCurve (f - C (C c)) → FiberDifferentialAtInfinity (f - C (C c)) A →
      (HasTranscendentalResidue2 O P.x → ¬ O.valuation (P.evalPolynomial f - c) < 1) →
        ∃ e ∈ O, P.evalPolynomial A / (P.evalPolynomial f - c) = e * P.jacobian4 u v := by
    intro c A hOff2 hAConditions hnot
    apply hFApplied
    rw [← eval_sub_rat_constant P f c, map_div₀, ← hermitian_pairing_neg_left, ← hermitian_pairing_neg_left]
    by_cases hxF : HasTranscendentalResidue2 O' P'.x
    · refine hH _ P' O' _ A (monic_sub_rat_constant hf hd c) hOff2 hAConditions (ne_top_of_comap_ne_top hc hO.1) hxF ?_
      rw [hermitian_pairing_neg_left, eval_sub_rat_constant, ← not_lt, valuation_map_lt_one_iff hc]
      rw [hx'] at hxF
      exact hnot (grid_boundary_of_map hc hxF)
    · exact hV _ P' O' _ A (monic_sub_rat_constant hf hd c) hOff2 hAConditions hq' hxF
  have n1 : HasTranscendentalResidue2 O P.x → ¬ O.valuation (P.evalPolynomial f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, heThreeEq, E₃⟩ := hpos b B hsb hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, hWitness, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) heThreeEq, ?_⟩
  rw [hA, show P.evalPolynomial A₁ * P.evalPolynomial A₂ * P.evalPolynomial B / ((P.evalPolynomial f - a) ^ 2 *
      (P.evalPolynomial f - b)) =
    P.evalPolynomial A₁ / (P.evalPolynomial f - a) * (P.evalPolynomial A₂ / (P.evalPolynomial f - a)) *
        (P.evalPolynomial B / (P.evalPolynomial f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end CubicCoverRegularityReduction

theorem cubic_cover_regularity_reduction : CubicCoverRegularityReduction :=
    CubicCoverRegularityReduction.cubic_cover_regular_of_expansions
end ArithmeticCore.Deduction2.RationalValues2
