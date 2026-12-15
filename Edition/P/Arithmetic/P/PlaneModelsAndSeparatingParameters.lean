/- Reading edition
Identifies a monic plane model with the minimal polynomial, derives a power basis and
separability criterion, and proves valuation bounds and congruences for bivariate
evaluations.
-/

module
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

private theorem algebra_map_aeval_gen (x : L) (p : k[X]) :
    algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) p) = aeval x p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem aeval_map_adjoin_gen_eq_aevalAeval (x y : L) (u : k[X][Y]) :
    aeval y (u.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom) = aevalAeval x y u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      aevalAeval_C, aevalAeval_Y]
    exact congrArg (· * y ^ n) (algebra_map_aeval_gen x a)

private theorem is_integral_of_monic_aeval_aeval_eq_zero (hG : G.Monic) (h0 : aevalAeval x y G = 0) :
    IsIntegral k⟮x⟯ y := by
  refine ⟨G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom, hG.map _, ?_⟩
  rw [← aeval_def, aeval_map_adjoin_gen_eq_aevalAeval]
  exact h0

private theorem adjoin_simple_adjoin_simple_eq_top (htop : adjoin k {x, y} = ⊤) : k⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective k <| by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact htop

private theorem nat_degree_minpoly_eq_finrank (hi : IsIntegral k⟮x⟯ y) (htop : adjoin k {x, y} = ⊤) :
    (minpoly k⟮x⟯ y).natDegree = finrank k⟮x⟯ L := by
  rw [← adjoin.finrank hi, adjoin_simple_adjoin_simple_eq_top htop, finrank_top']

private theorem separable_iff_generator_separable (htop : adjoin k {x, y} = ⊤) :
    Algebra.IsSeparable k⟮x⟯ L ↔ IsSeparable k⟮x⟯ y := by
  rw [← isSeparable_adjoin_simple_iff_isSeparable,
    AlgEquiv.Algebra.isSeparable_iff ((equivOfEq (adjoin_simple_adjoin_simple_eq_top htop)).trans topEquiv)]

theorem IsPlaneModel.finite_dimensional (h : IsPlaneModel x y G) : FiniteDimensional k⟮x⟯ L :=
  have := adjoin.finiteDimensional (is_integral_of_monic_aeval_aeval_eq_zero h.monic h.aeval_eq_zero)
  Module.Finite.equiv
    ((equivOfEq (adjoin_simple_adjoin_simple_eq_top h.heightBound22)).trans topEquiv).toLinearEquiv

theorem IsPlaneModel.nat_degree_pos (h : IsPlaneModel x y G) : 0 < G.natDegree := by
  have := h.finite_dimensional
  rw [h.natDegree_eq]
  exact Module.finrank_pos

theorem IsPlaneModel.adjoin_generator_eq_top (h : IsPlaneModel x y G) : k⟮x⟯⟮y⟯ = ⊤ :=
  adjoin_simple_adjoin_simple_eq_top h.heightBound22

theorem IsPlaneModel.minpoly_eq_map_aeval (h : IsPlaneModel x y G) :
    minpoly k⟮x⟯ y = G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom := by
  have hi := is_integral_of_monic_aeval_aeval_eq_zero h.monic h.aeval_eq_zero
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (h.monic.map _)
    (minpoly.dvd _ _ ?_) ?_).symm
  · rw [aeval_map_adjoin_gen_eq_aevalAeval]
    exact h.aeval_eq_zero
  · rw [h.monic.natDegree_map, h.natDegree_eq, nat_degree_minpoly_eq_finrank hi h.heightBound22]

theorem IsPlaneModel.exists_power_basis (h : IsPlaneModel x y G) :
    ∃ pb : PowerBasis k⟮x⟯ L, pb.gen = y ∧ pb.dim = G.natDegree := by
  refine ⟨(adjoin.powerBasis (is_integral_of_monic_aeval_aeval_eq_zero h.monic h.aeval_eq_zero)).map
    ((equivOfEq h.adjoin_generator_eq_top).trans topEquiv), ?_, ?_⟩
  · simp
  · rw [PowerBasis.map_dim, adjoin.powerBasis_dim, h.minpoly_eq_map_aeval, h.monic.natDegree_map]

theorem IsPlaneModel.eq_zero_of_degree_lt_of_eval_zero (h : IsPlaneModel x y G) {u : k[X][Y]}
    (hu : u.degree < G.natDegree) (h0 : aevalAeval x y u = 0) : u = 0 := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯) := by
    refine Function.Injective.of_comp (f := algebraMap k⟮x⟯ L) ?_
    convert transcendental_iff_injective.1 h.transcendental using 1
    ext p
    exact algebra_map_aeval_gen x p
  have hm : u.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom = 0 := by
    by_contra hNonzero
    have h1 := minpoly.degree_le_of_ne_zero k⟮x⟯ y hNonzero (by rw [aeval_map_adjoin_gen_eq_aevalAeval]; exact h0)
    rw [h.minpoly_eq_map_aeval, degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj] at h1
    exact absurd ((degree_eq_natDegree h.monic.ne_zero).symm.trans_le h1) (not_le.2 hu)
  exact Polynomial.map_injective _ hinj (by rw [hm, Polynomial.map_zero])

theorem IsPlaneModel.aeval_aeval_eq_zero_iff_dvd (h : IsPlaneModel x y G) {u : k[X][Y]} :
    aevalAeval x y u = 0 ↔ G ∣ u := by
  refine ⟨fun h0 => (modByMonic_eq_zero_iff_dvd h.monic).1 (h.eq_zero_of_degree_lt_of_eval_zero ?_ ?_), ?_⟩
  · exact (degree_modByMonic_lt u h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
  · have := congrArg (aevalAeval x y) (modByMonic_add_div u G)
    rwa [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero, h0] at this
  · rintro ⟨w, rfl⟩
    rw [map_mul, h.aeval_eq_zero, zero_mul]

theorem IsPlaneModel.unique2 {G' : k[X][Y]} (h : IsPlaneModel x y G) (h' : IsPlaneModel x y G') :
    G = G' :=
  eq_of_monic_of_associated h.monic h'.monic <| associated_of_dvd_dvd
    (h.aeval_aeval_eq_zero_iff_dvd.1 h'.aeval_eq_zero) (h'.aeval_aeval_eq_zero_iff_dvd.1 h.aeval_eq_zero)

theorem plane_model_of_irreducible (hx : Transcendental k x) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤)
    (hirr : Irreducible (G.map (algebraMap k[X] (RatFunc k)))) : IsPlaneModel x y G := by
  have hMapEq12 : G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom =
      mapEquiv (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
        (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun p => ?_
    simp
  have hi : Irreducible (G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom) := by
    rw [hMapEq12]
    exact (MulEquiv.irreducible_iff (mapEquiv _).toMulEquiv).2 hirr
  have hm := minpoly.eq_of_irreducible_of_monic hi (by rw [aeval_map_adjoin_gen_eq_aevalAeval]; exact h0) (hG.map _)
  refine ⟨hx, hG, h0, htop, ?_⟩
  rw [← nat_degree_minpoly_eq_finrank (is_integral_of_monic_aeval_aeval_eq_zero hG h0) htop, ← hm, hG.natDegree_map]

theorem IsPlaneModel.derivative_ne_zero_iff_separating (h : IsPlaneModel x y G) :
    aevalAeval x y (derivative G) ≠ 0 ↔ IsSeparatingElement k x := by
  have hi := is_integral_of_monic_aeval_aeval_eq_zero h.monic h.aeval_eq_zero
  rw [IsSeparatingElement, and_iff_right h.transcendental, separable_iff_generator_separable h.heightBound22,
    ← aeval_map_adjoin_gen_eq_aevalAeval, ← derivative_map, ← h.minpoly_eq_map_aeval]
  refine ⟨fun hd => (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 ?_,
    fun hs => hs.aeval_derivative_ne_zero (minpoly.aeval _ _)⟩
  rintro hz
  exact hd (by rw [hz, map_zero])

theorem separating_of_finrank_ne_zero (hx : Transcendental k x) (htop : adjoin k {x, y} = ⊤)
    (hn : (finrank k⟮x⟯ L : k) ≠ 0) : IsSeparatingElement k x := by
  have hpos : 0 < finrank k⟮x⟯ L := Nat.pos_of_ne_zero (by rintro h; simp [h] at hn)
  have := Module.finite_of_finrank_pos hpos
  have hi : IsIntegral k⟮x⟯ y := .of_finite k⟮x⟯ y
  have hdeg := nat_degree_minpoly_eq_finrank hi htop
  refine ⟨hx, (separable_iff_generator_separable htop).2 <|
    (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 fun hd => hn ?_⟩
  rw [← hdeg] at hpos ⊢
  have := congrArg (coeff · ((minpoly k⟮x⟯ y).natDegree - 1)) hd
  simp only [coeff_derivative, Nat.sub_add_cancel hpos, (minpoly.monic hi).coeff_natDegree, one_mul,
    coeff_zero] at this
  rw [Nat.cast_pred hpos, sub_add_cancel, ← map_natCast (algebraMap k k⟮x⟯)] at this
  exact (map_eq_zero_iff _ (algebraMap k k⟮x⟯).injective).1 this

private theorem eval_map_aeval_eq_aeval_aeval (x y : L) (u : k[X][Y]) :
    u.eval₂ (aeval x).toRingHom y = aevalAeval x y u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rfl

private theorem valuation_algebra_map_le_one5 (P : Place2 k L) (a : k) : P.1 (algebraMap k L a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (P.2.2 a ha).le

private theorem valuation_aeval_le_one2 (P : Place2 k L) (hx : P.1 x ≤ 1) (p : k[X]) :
    P.1 (aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (valuation_algebra_map_le_one5 P c) (pow_le_one' hx n)

theorem valuation_aevalAeval_le_one (P : Place2 k L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (u : k[X][Y]) :
    P.1 (aevalAeval x y u) ≤ 1 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_mul, map_pow]
    exact mul_le_one' (valuation_aeval_le_one2 P hx p) (pow_le_one' hy n)

theorem valuation_root_le_one_of_monic (P : Place2 k L) (hG : G.Monic) (h0 : aevalAeval x y G = 0)
    (hx : P.1 x ≤ 1) : P.1 y ≤ 1 := by
  let f := (aeval x).toRingHom.codRestrict P.1.integer fun p => valuation_aeval_le_one2 P hx p
  have hf : (algebraMap P.1.integer L).comp f = (aeval x).toRingHom := RingHom.ext fun _ => rfl
  refine (Valuation.integer.integers P.1).mem_of_integral ⟨G.map f, hG.map f, ?_⟩
  rw [eval₂_map, hf, eval_map_aeval_eq_aeval_aeval]
  exact h0

private theorem valuation_mul_sub_const_lt_one (P : Place2 k L) {z w : L} {a b : k}
    (hz : P.1 (z - algebraMap k L a) < 1) (hw : P.1 (w - algebraMap k L b) < 1) :
    P.1 (z * w - algebraMap k L (a * b)) < 1 := by
  have e : z * w - algebraMap k L (a * b) = (z - algebraMap k L a) * (w - algebraMap k L b) +
      algebraMap k L a * (w - algebraMap k L b) + algebraMap k L b * (z - algebraMap k L a) := by
    rw [map_mul]
    ring
  rw [e]
  refine P.1.map_add_lt (P.1.map_add_lt ?_ ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' hz.le).trans_lt hw
  · exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one5 P a)).trans_lt hw
  · exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one5 P b)).trans_lt hz

private theorem valuation_pow_sub_base_lt_one (P : Place2 k L) {z : L} {a : k}
    (hz : P.1 (z - algebraMap k L a) < 1) (n : ℕ) : P.1 (z ^ n - algebraMap k L (a ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact valuation_mul_sub_const_lt_one P ih hz

theorem valuation_aevalAeval_sub_base_lt_one (P : Place2 k L) {a b : k} (hx : P.1 (x - algebraMap k L a) < 1)
    (hy : P.1 (y - algebraMap k L b) < 1) (u : k[X][Y]) :
    P.1 (aevalAeval x y u - algebraMap k L (u.evalEval a b)) < 1 := by
  have hX : ∀ p : k[X], P.1 (aeval x p - algebraMap k L (p.eval a)) < 1 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, eval_add, map_add, add_sub_add_comm]; exact P.1.map_add_lt hp hq
    | monomial n c =>
      rw [aeval_monomial, eval_monomial]
      exact valuation_mul_sub_const_lt_one P (by simp) (valuation_pow_sub_base_lt_one P hx n)
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, evalEval_add, map_add, add_sub_add_comm]
    exact P.1.map_add_lt hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, evalEval_mul,
      evalEval_pow, evalEval_C, evalEval_X]
    exact valuation_mul_sub_const_lt_one P (hX p) (valuation_pow_sub_base_lt_one P hy n)

end ArithmeticCore.FrobeniusProjectiveFiltration
