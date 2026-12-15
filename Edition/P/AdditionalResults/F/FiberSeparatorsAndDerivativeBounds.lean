/- Reading edition
Uses residue polynomials and vanishing orders along a fiber to establish integrality and
full degree of a separator’s minimal polynomial and bound derivatives at roots.
-/

module

public import P.AdditionalResults.S.SeparatingSimpleSubfield

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField Polynomial
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem pow_dvd_of_valuation_le {Q : Place2 k F} {y : F} {c : k}
    (hy : Q.1 (y - algebraMap k F c) = WithZero.exp (-1)) {p : k[X]} (hp : p ≠ 0) {e : ℕ}
    (he : Q.1 (aeval y p) ≤ WithZero.exp (-(e : ℤ))) : (X - C c) ^ e ∣ p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [← le_rootMultiplicity_iff hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hy1 : Q.1 y ≤ 1 := by
    rw [← sub_add_cancel y (algebraMap k F c)]
    exact Q.1.map_add_le (hy ▸ hlt.le) (valuation_constant_le_one Q c)
  have hqc : q.eval c ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have hEvalNormOne : Q.1 (aeval y q) = 1 := by
    obtain ⟨r, hr⟩ : X - C c ∣ q - C (q.eval c) := dvd_iff_isRoot.2 (by simp)
    have e1 : aeval y q = algebraMap k F (q.eval c) + (y - algebraMap k F c) * aeval y r := by
      have := congrArg (aeval y) hr
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      linear_combination this
    have hc1 : Q.1 (algebraMap k F (q.eval c)) = 1 := Q.2.2 _ hqc
    have hyr : Q.1 ((y - algebraMap k F c) * aeval y r) < 1 := by
      rw [map_mul, hy]
      exact mul_lt_one_of_lt_of_le hlt (valuation_aeval_le_one4 Q hy1 r)
    rw [e1, Q.1.map_add_eq_of_lt_left (hc1.symm ▸ hyr), hc1]
  have hWitness : Q.1 (aeval y p) = WithZero.exp (-(rootMultiplicity c p : ℤ)) := by
    conv_lhs => rw [hpq]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hy, hEvalNormOne, mul_one,
      ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [hWitness, WithZero.exp_le_exp] at he
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem sum_multiplicities_le_natDegree (S : Finset (Place2 k F)) {y : F} {c : Place2 k F → k}
    (hc : Set.InjOn c S) (hy : ∀ Q ∈ S, Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
    (e : Place2 k F → ℕ) {p : k[X]} (hp : p ≠ 0)
    (he : ∀ Q ∈ S, Q.1 (aeval y p) ≤ WithZero.exp (-(e Q : ℤ))) :
    ∑ Q ∈ S, e Q ≤ p.natDegree := by
  have hd : ∏ Q ∈ S, (X - C (c Q)) ^ e Q ∣ p :=
    Finset.prod_dvd_of_coprime (fun Q hQ Q' hQ' hPlacesNe =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id
        fun h => hPlacesNe (hc hQ hQ' h)).pow)
      fun Q hQ => pow_dvd_of_valuation_le (hy Q hQ) hp (he Q hQ)
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _] at this
  simpa using this

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem valuation_le_exp_neg_one_of_lt_one2 (P : Place2 k F) {f : F} (hf : P.1 f < 1) :
    P.1 f ≤ WithZero.exp (-1) := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · simp
  have := (P.order_pos_iff_valuation_lt_one hfNeZero3).2 hf
  rw [P.v_eq_sum_V hfNeZero3, WithZero.exp_le_exp]
  omega

theorem exists_polynomial_expansion_in_element (b : Place2 k F) {w : F} (hw : b.ord2 w = 1) (N : ℕ) {a : F}
    (ha : b.1 a ≤ 1) : ∃ (p : k[X]) (a' : F), b.1 a' ≤ 1 ∧ a = aeval w p + w ^ N * a' := by
  induction N with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ N ih =>
    obtain ⟨p, a', ha', e⟩ := ih
    have hwNeZero2 : w ≠ 0 := fun h => by simp [h, Place2.ord2] at hw
    refine ⟨p + C (b.ev a') * X ^ N, (a' - algebraMap k F (b.ev a')) / w, ?_, ?_⟩
    · have h1 := valuation_le_exp_neg_one_of_lt_one2 b (b.valuation_sub_ev_lt_one ha')
      rw [map_div₀, b.v_eq_sum_V hwNeZero2, hw]
      exact div_le_one_of_le₀ h1 zero_le
    · rw [e, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
      field_simp
      ring

def residuePolynomial (b : Place2 k F) (p : F[X]) : k[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (b.ev (p.coeff i)) * X ^ i

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem residuePolynomial_coeff (b : Place2 k F) (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (residuePolynomial b p).coeff i = b.ev (p.coeff i) := by
  simp only [residuePolynomial, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show i < p.natDegree + 1 by omega, ite_true]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem natDegree_residuePolynomial_le (b : Place2 k F) (p : F[X]) :
    (residuePolynomial b p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

section ValuationSection

variable {x : F} [hasGraphSizeBound k k⟮x⟯]

theorem valuation_le_exp_neg_ramification (Q : Place2 k F) {a : k⟮x⟯}
    (ha : ((placeRestriction x).upper_companion Q).1 a < 1) :
    Q.1 (a : F) ≤ WithZero.exp (-(placeRestriction x).e Q) := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have h1 := (((placeRestriction x).upper_companion Q).order_pos_iff_valuation_lt_one a0).2 ha
  have h2 := (placeRestriction x).order_map Q a
  have he := (placeRestriction x).ramification_index_pos Q
  have hPhiNeZero : (placeRestriction x).φ a ≠ 0 := (_root_.map_ne_zero _).2 a0
  change Q.1 ((placeRestriction x).φ a) ≤ _
  rw [Q.v_eq_sum_V hPhiNeZero, WithZero.exp_le_exp, h2]
  nlinarith

theorem valuation_le_one_of_lies_over (Q : Place2 k F) {a : k⟮x⟯} (ha : ((placeRestriction x).upper_companion Q).1 a ≤ 1) :
    Q.1 (a : F) ≤ 1 :=
  (((placeRestriction x).over_iff_image_eq Q _).2 rfl a).2 ha

theorem valuation_aeval_sub_residuePolynomial_le (Q : Place2 k F) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((placeRestriction x).upper_companion Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1) :
    Q.1 (aeval y p - aeval y (residuePolynomial ((placeRestriction x).upper_companion Q) p)) ≤
      WithZero.exp (-(placeRestriction x).e Q) := by
  set b := (placeRestriction x).upper_companion Q
  have e : aeval y p - aeval y (residuePolynomial b p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i - algebraMap k k⟮x⟯ (b.ev (p.coeff i)) : k⟮x⟯) : F) * y ^ i := by
    rw [aeval_eq_sum_range, residuePolynomial, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← sub_mul, AddSubgroupClass.coe_sub]
    rfl
  rw [e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (valuation_le_exp_neg_ramification Q (b.valuation_sub_ev_lt_one (hp i))) (pow_le_one' hy _)).trans_eq
    (mul_one _)

variable (b : Place2 k k⟮x⟯) {y : F} {c : Place2 k F → k}
  (hc : Set.InjOn c ((placeRestriction x).finite_preimage b).toFinset)
  (hy : ∀ Q, (placeRestriction x).upper_companion Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

omit [hasGraphSizeBound k F] hc in
theorem valuation_le_one_of_shifted_residue (Q : Place2 k F) (hQ : (placeRestriction x).upper_companion Q = b) : Q.1 y ≤ 1 := by
  rw [← sub_add_cancel y (algebraMap k F (c Q))]
  refine Q.1.map_add_le ?_ (valuation_constant_le_one Q _)
  rw [hy Q hQ, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem residuePolynomial_degree_bound {p : k⟮x⟯[X]} (hp : ∀ i, b.1 (p.coeff i) ≤ 1)
    (hr : residuePolynomial b p ≠ 0) (hWitness : ∀ Q, (placeRestriction x).upper_companion Q = b →
      Q.1 (aeval y p) ≤ WithZero.exp (-(placeRestriction x).e Q)) :
    ((placeRestriction (k := k) x).indexWeight : ℤ) ≤ p.natDegree := by
  set m := placeRestriction (k := k) x
  set S := (m.finite_preimage b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.upper_companion Q = b := (m.finite_preimage b).mem_toFinset
  have key := sum_multiplicities_le_natDegree S hc (fun Q hQ => hy Q (hS.1 hQ))
    (fun Q => (m.e Q).toNat) hr fun Q hQ => by
      have h1 := hWitness Q (hS.1 hQ)
      have h2 := valuation_aeval_sub_residuePolynomial_le Q (p := p) (by rw [hS.1 hQ]; exact hp)
        (valuation_le_one_of_shifted_residue b hy Q (hS.1 hQ))
      rw [hS.1 hQ] at h2
      rw [Int.toNat_of_nonneg (m.ramification_index_pos Q).le]
      have := Valuation.map_sub_le Q.1 h1 h2
      rwa [sub_sub_cancel] at this
  rw [← sum_ramification_eq_degree m b]
  have h3 := natDegree_residuePolynomial_le b p
  calc ∑ Q ∈ S, m.e Q = ((∑ Q ∈ S, (m.e Q).toNat : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun Q _ => (Int.toNat_of_nonneg (m.ramification_index_pos Q).le).symm
    _ ≤ p.natDegree := by exact_mod_cast key.trans h3

theorem valuation_coeff_le_one_of_aeval_le_one {p : k⟮x⟯[X]}
    (hIndexWeightEq : (p.natDegree : ℤ) < (placeRestriction (k := k) x).indexWeight)
    (hWitness : ∀ Q, (placeRestriction x).upper_companion Q = b → Q.1 (aeval y p) ≤ 1) (i : ℕ) :
    b.1 (p.coeff i) ≤ 1 := by
  by_contra hi
  push Not at hi
  obtain ⟨j, hJMemRange, hj⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => b.1 (p.coeff i)) ⟨0, by simp⟩
  have hmax : ∀ i, b.1 (p.coeff i) ≤ b.1 (p.coeff j) := fun i => by
    by_cases h : i ≤ p.natDegree
    · exact hj i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  set a := p.coeff j
  have hOneLtVal : 1 < b.1 a := hi.trans_le (hmax i)
  have a0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at hOneLtVal
    exact not_lt_of_ge zero_le hOneLtVal
  set p' := C a⁻¹ * p
  have hp' : ∀ i, b.1 (p'.coeff i) ≤ 1 := fun i => by
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i) zero_le
  have hScaledNatDegree : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero a0)
  have hr : residuePolynomial b p' ≠ 0 := by
    intro h
    have := residuePolynomial_coeff b p' (i := j) (by rw [hScaledNatDegree]; simp at hJMemRange; omega)
    rw [h, coeff_zero, coeff_C_mul, inv_mul_cancel₀ a0, b.ev_eq_of_residue (a := 1) (by simp)] at this
    exact zero_ne_one this
  have hv' : ∀ Q, (placeRestriction x).upper_companion Q = b →
      Q.1 (aeval y p') ≤ WithZero.exp (-(placeRestriction x).e Q) := fun Q hQ => by
    have hlt : ((placeRestriction x).upper_companion Q).1 a⁻¹ < 1 := by
      rw [hQ, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hOneLtVal
    rw [map_mul, aeval_C, map_mul]
    exact (mul_le_mul' (valuation_le_exp_neg_ramification Q hlt) (hWitness Q hQ)).trans_eq (mul_one _)
  have := residuePolynomial_degree_bound b hc hy hp' hr hv'
  rw [hScaledNatDegree] at this
  omega

end ValuationSection

section Generator

variable {x : F} [hasGraphSizeBound k k⟮x⟯] (b : Place2 k k⟮x⟯) {y : F} {c : Place2 k F → k}
  (hc : Set.InjOn c ((placeRestriction x).finite_preimage b).toFinset)
  (hy : ∀ Q, (placeRestriction x).upper_companion Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

theorem minpoly_integral_and_natDegree_eq :
    (∀ i, b.1 ((minpoly k⟮x⟯ y).coeff i) ≤ 1) ∧
      ((minpoly k⟮x⟯ y).natDegree : ℤ) = (placeRestriction (k := k) x).indexWeight := by
  set m := placeRestriction (k := k) x
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_induced_algebra m
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  have hGMonic : G.Monic := minpoly.monic hyi
  have hGPosDegree : 0 < G.natDegree := minpoly.natDegree_pos hyi
  have hGDegLeWeight : (G.natDegree : ℤ) ≤ m.indexWeight := by
    have h1 : G.natDegree ≤ Module.finrank k⟮x⟯ F := minpoly.natDegree_le y
    have h2 : Module.finrank k⟮x⟯ F = m.indexWeight := finrank_induced_algebra_eq_degree m
    omega
  have hp0 : (X ^ G.natDegree - G).natDegree < G.natDegree := by
    rcases eq_or_ne (X ^ G.natDegree - G) 0 with h | h
    · rw [h, natDegree_zero]
      exact hGPosDegree
    · rw [natDegree_lt_iff_degree_lt h]
      calc (X ^ G.natDegree - G).degree < (X ^ G.natDegree : k⟮x⟯[X]).degree :=
            degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hGMonic.ne_zero])
              (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, hGMonic.leadingCoeff])
        _ = G.natDegree := degree_X_pow _
  have hc0 := valuation_coeff_le_one_of_aeval_le_one b hc hy (p := X ^ G.natDegree - G)
    (lt_of_lt_of_le (by exact_mod_cast hp0) hGDegLeWeight)
    fun Q hQ => by
      rw [map_sub, minpoly.aeval, sub_zero, map_pow, aeval_X, map_pow]
      exact pow_le_one' (valuation_le_one_of_shifted_residue b hy Q hQ) _
  have hG : ∀ i, b.1 (G.coeff i) ≤ 1 := fun i => by
    have e : G.coeff i = (X ^ G.natDegree : k⟮x⟯[X]).coeff i - (X ^ G.natDegree - G).coeff i := by
      rw [coeff_sub]
      ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ (hc0 i)
    rw [coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hG, le_antisymm hGDegLeWeight (residuePolynomial_degree_bound b hc hy hG ?_ fun Q _ => ?_)⟩
  · intro h
    have := residuePolynomial_coeff b G (i := G.natDegree) le_rfl
    rw [h, coeff_zero, hGMonic.coeff_natDegree, b.ev_eq_of_residue (a := 1) (by simp)] at this
    exact zero_ne_one this
  · rw [minpoly.aeval, map_zero]
    exact zero_le

theorem adjoin_singleton_eq_top : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_induced_algebra (placeRestriction (k := k) x)
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  have h1 : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hyi, IntermediateField.finrank_top']
    have := (minpoly_integral_and_natDegree_eq b hc hy).2
    have h2 : Module.finrank k⟮x⟯ F = (placeRestriction (k := k) x).indexWeight :=
      finrank_induced_algebra_eq_degree (placeRestriction (k := k) x)
    omega)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, h1]
  rfl

end Generator

section Derivative

variable {x : F} [hasGraphSizeBound k k⟮x⟯]

theorem valuation_derivative_le_of_integral {w : k⟮x⟯} (hIntegral35 : IsSeparatingElement k (w : F)) (Q : Place2 k F)
    (hb : ((placeRestriction x).upper_companion Q).ord2 w = 1) {a : k⟮x⟯}
    (ha : ((placeRestriction x).upper_companion Q).1 a ≤ 1) :
    Q.1 (derivativeWrt k Q.u (a : F)) ≤ Q.1 (derivativeWrt k Q.u (w : F)) := by
  set δ := derivativeWrt k Q.u
  set b := (placeRestriction x).upper_companion Q
  have hDeltaNeZero : δ (w : F) ≠ 0 := (isSeparating_iff_derivative_ne_zero (uniformizer_isSeparating Q)).1 hIntegral35
  obtain ⟨p, a', ha', e⟩ := exists_polynomial_expansion_in_element b hb (Q.ord2 (δ (w : F))).toNat ha
  set N := (Q.ord2 (δ (w : F))).toNat
  have hcoe : (a : F) = aeval (w : F) p + (w : F) ^ N * (a' : F) := by
    have := congrArg (IntermediateField.val k⟮x⟯) e
    rwa [map_add, map_mul, map_pow, ← aeval_algHom_apply] at this
  have hreg : Q.1 (a' : F) ≤ 1 := valuation_le_one_of_lies_over Q ha'
  have hwNeZero2 : w ≠ 0 := fun h => by simp [h, Place2.ord2] at hb
  have hw1 : Q.1 (w : F) ≤ WithZero.exp (-1) :=
    (valuation_le_exp_neg_ramification Q ((b.order_pos_iff_valuation_lt_one hwNeZero2).1 (by omega))).trans
      (WithZero.exp_le_exp.2 (by have := (placeRestriction x).ramification_index_pos Q; omega))
  have hWNormLeOne : Q.1 (w : F) ≤ 1 :=
    hw1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have hPowNormLeDelta : Q.1 ((w : F) ^ N) ≤ Q.1 (δ (w : F)) := by
    rw [map_pow, Q.v_eq_sum_V hDeltaNeZero]
    calc Q.1 (w : F) ^ N ≤ WithZero.exp (-1) ^ N := pow_le_pow_left₀ zero_le hw1 N
      _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
      _ ≤ WithZero.exp (-Q.ord2 (δ (w : F))) :=
        WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (Q.ord2 (δ (w : F))); omega)
  have hN : Q.1 (N : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact valuation_constant_le_one Q _
  rw [hcoe, map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine Q.1.map_add_le ?_ (Q.1.map_add_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul' (valuation_aeval_le_one4 Q hWNormLeOne _) le_rfl).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' hPowNormLeDelta (valuation_derivative_le_one Q hreg)).trans_eq (mul_one _)
  · rw [map_mul, map_mul, map_mul, map_pow]
    calc _ ≤ 1 * (1 * (1 * Q.1 (δ (w : F)))) :=
          mul_le_mul' hreg (mul_le_mul' hN (mul_le_mul' (pow_le_one' hWNormLeOne _) le_rfl))
      _ = _ := by simp

omit [IsAlgClosed k] [hasGraphSizeBound k F] [hasGraphSizeBound k k⟮x⟯] in
theorem derivation_aeval_sub_derivative (δ : Derivation k F F) (p : k⟮x⟯[X]) (y : F) :
    δ (aeval y p) - aeval y (derivative p) * δ y =
      ∑ i ∈ Finset.range (p.natDegree + 1), y ^ i * δ ((p.coeff i : k⟮x⟯) : F) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, derivative_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, map_mul (aeval y), map_mul (aeval y), aeval_C, aeval_C,
    map_pow (aeval y), aeval_X, Derivation.leibniz,
    Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply,
    map_pow, aeval_X]
  ring

theorem valuation_derivative_aeval_mul_le {w : k⟮x⟯} (hIntegral35 : IsSeparatingElement k (w : F)) (Q : Place2 k F)
    (hb : ((placeRestriction x).upper_companion Q).ord2 w = 1) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((placeRestriction x).upper_companion Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1)
    (hpy : aeval y p = 0) :
    Q.1 (aeval y (derivative p) * derivativeWrt k Q.u y) ≤ Q.1 (derivativeWrt k Q.u (w : F)) := by
  have e := derivation_aeval_sub_derivative (derivativeWrt k Q.u) p y
  rw [hpy, map_zero, zero_sub] at e
  rw [← Valuation.map_neg, e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (pow_le_one' hy _) (valuation_derivative_le_of_integral hIntegral35 Q hb (hp i))).trans_eq
    (one_mul _)

end Derivative

end FunctionFields
