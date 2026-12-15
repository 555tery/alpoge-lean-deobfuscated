/- Reading edition
Relates unit valuations along fibers to nonvanishing of norm polynomials, computes their
degrees from pole growth, and derives a unit criterion from monic equations.
-/

module
public import P.Arithmetic.P.PlaneModelsWithWeightedDegree
public import P.AdditionalResults.P.PlacesOfASimpleFunctionField
public import P.AdditionalResults.F.FunctionFieldNormOrdersAndResidues

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L] {x u : L} {c : k[X]}

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem valuation_aeval_eq_pow_of_one_lt {K : Type} [Field K] [Algebra k K] {P : Place2 k K} {z : K}
    (hz : 1 < P.1 z) {q : k[X]} (hq : q ≠ 0) : P.1 (aeval z q) = P.1 z ^ q.natDegree := by
  have hZero : z ≠ 0 := by rintro rfl; simp at hz
  have htop :
      P.1 (aeval z (monomial q.natDegree (q.coeff q.natDegree))) = P.1 z ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.v_eq_sum_V hZero, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hz
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [hZero]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 z ^ i := by gcongr; exact valuation_constant_le_one P _
    _ < _ := by
      rw [one_mul, P.v_eq_sum_V hZero, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hz

theorem norm_poly_eval_ne_zero_of_units (hx : IsSeparatingElement k x) (hc : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c) {a : k}
    (h : ∀ Q : Place2 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 u = 1) : c.eval a ≠ 0 := by
  have := functionField_adjoin_simple (k := k) hx
  obtain ⟨b, ⟨hb, -⟩, -⟩ := existsUnique_zero_place hx a
  have hb1 : b.1 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) < 1 :=
    (b.order_pos_iff_valuation_lt_one fun e => by simp [e, Place2.ord2] at hb).1 hb
  have hn : b.1 ((placeRestriction (k := k) x).digitIndex u) = 1 :=
    val_norm_eq_one_of_fiber (placeRestriction x) fun Q hQ => h Q <| by
      have h0 := (residue_over_zero_place hx a Q b hb).1 hQ
      exact (Q.order_pos_iff_valuation_lt_one fun e => by simp [e, Place2.ord2] at h0).1 h0
  change b.1 (Algebra.norm k⟮x⟯ u) = 1 at hn
  rw [hc] at hn
  intro h0
  obtain ⟨d, hd⟩ := dvd_iff_isRoot.2 h0
  rw [hd, map_mul, map_mul, map_sub, aeval_X, aeval_C] at hn
  exact lt_irrefl _ (hn ▸ (mul_le_of_le_one_right' (valuation_aeval_le_one4 b (val_le_one_of_sub_constant_lt_one b hb1) d)).trans_lt hb1)

theorem norm_poly_degree_of_pole_growth (hx : IsSeparatingElement k x) (hc : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c) {D : ℕ}
    (h : ∀ Q : Place2 k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ D) : c ≠ 0 ∧ c.natDegree = finrank k⟮x⟯ L * D := by
  have := functionField_adjoin_simple (k := k) hx
  have := finite_dimensional_over_parameter hx.1
  obtain ⟨b, ⟨hb, hb1⟩, -⟩ := existsUnique_pole_place hx
  have hUpperEstimate : ∀ Q, (placeRestriction (k := k) x).upper_companion Q = b → 1 < Q.1 x := fun Q hQ => by
    have := (residue_over_pole_place hx Q b hb).1 hQ
    exact not_le.1 fun h' => by have := (Q.order_nonneg_iff_valuation_le_one2 x).2 h'; omega
  obtain ⟨Q, hQ⟩ := (placeRestriction (k := k) x).induced_place_surjective b
  have hQLower := hUpperEstimate Q hQ
  have hx0 : x ≠ 0 := by rintro rfl; simp at hQLower
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := h Q hQLower
    rw [map_zero] at this
    exact pow_ne_zero D ((_root_.map_ne_zero _).2 hx0) this.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact Algebra.norm_ne_zero_iff.2 hu0 hc
  refine ⟨hc0, ?_⟩
  have hn : b.1 ((placeRestriction (k := k) x).digitIndex (u * (x ^ D)⁻¹)) = 1 :=
    val_norm_eq_one_of_fiber (placeRestriction x) fun Q' hQ' => by
      rw [map_mul, map_inv₀, map_pow, h Q' (hUpperEstimate Q' hQ'),
        mul_inv_cancel₀ (pow_ne_zero D ((_root_.map_ne_zero _).2 hx0))]
  change b.1 (Algebra.norm k⟮x⟯ (u * (x ^ D)⁻¹)) = 1 at hn
  have e : (x ^ D)⁻¹ = algebraMap k⟮x⟯ L ((AdjoinSimple.gen k x ^ D)⁻¹) := by
    rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
  have hXiNeZero : AdjoinSimple.gen k x ≠ 0 := by rintro h0; simp [h0, Place2.ord2] at hb1
  have hξ : b.1 (AdjoinSimple.gen k x) = WithZero.exp 1 := by rw [b.v_eq_sum_V hXiNeZero, hb1, neg_neg]
  rw [e, map_mul, Algebra.norm_algebraMap, hc, map_mul, map_pow, map_inv₀, map_pow,
    valuation_aeval_eq_pow_of_one_lt (hξ ▸ by decide) hc0, hξ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    ← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_inj] at hn
  simp only [nsmul_eq_mul, mul_one] at hn
  have : (c.natDegree : ℤ) = finrank k⟮x⟯ L * D := by linarith
  exact_mod_cast this

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem valuation_eq_one_of_monic_unit_coeff {χ : k[X][Y]} (hχ : χ.Monic) (h0 : aevalAeval x u χ = 0) {P : Place2 k L}
    (hx : P.1 x ≤ 1) (h : P.1 (aeval x (χ.coeff 0)) = 1) : P.1 u = 1 := by
  have hu := valuation_root_le_one_of_monic P hχ h0 hx
  refine hu.antisymm (not_lt.1 fun hlt => ?_)
  have e := congrArg (aevalAeval x u) (divX_mul_X_add χ)
  rw [map_add, map_mul, aevalAeval_C, aevalAeval_Y, h0] at e
  have e' : aeval x (χ.coeff 0) = -(aevalAeval x u χ.divX * u) := eq_neg_of_add_eq_zero_right e
  rw [e', Valuation.map_neg, map_mul] at h
  exact lt_irrefl _ (h ▸ (mul_le_of_le_one_left'
    (valuation_aevalAeval_le_one P hx hu _)).trans_lt hlt)

end ArithmeticCore.FrobeniusProjectiveFiltration
