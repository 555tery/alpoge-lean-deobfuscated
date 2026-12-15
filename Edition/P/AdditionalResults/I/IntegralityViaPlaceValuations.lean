/- Reading edition
Characterizes integrality over k[x] in a function field as nonnegativity at every place
where x is nonnegative, and deduces that minimal polynomial coefficients and traces are
polynomials in x of bounded degree.
-/

module
public import P.AdditionalResults.P.PlaceSumsOverSimpleFieldFibers

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField Polynomial
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem isIntegral_polynomial_of_adjoin {x f : F} [Algebra k[X] F]
    (hA : ∀ q, algebraMap k[X] F q = aeval x q)
    (hf : IsIntegral (Algebra.adjoin k {x}) f) : IsIntegral k[X] f := by
  obtain ⟨p, pm, hp⟩ := hf
  let φ : k[X] →+* Algebra.adjoin k {x} :=
    (aeval (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : Algebra.adjoin k {x})).toRingHom
  have hφ : Function.Surjective φ := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact ⟨q, Subtype.ext (by simp [φ, aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqMonic⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts p).2 fun n => hφ _) pm
  refine ⟨q, hqMonic, ?_⟩
  have e : (algebraMap (Algebra.adjoin k {x}) F).comp φ = algebraMap k[X] F :=
    ringHom_ext (fun a => by simp [φ, hA]) (by simp [φ, hA])
  rw [← e, ← eval₂_map, hq]
  exact hp

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem algebraMap_polynomial_eq_aeval_gen {x : F} [Algebra k[X] k⟮x⟯] [Algebra k[X] F]
    [IsScalarTower k[X] k⟮x⟯ F] (e : ∀ q, algebraMap k[X] F q = aeval x q) (q : k[X]) :
    algebraMap k[X] k⟮x⟯ q = aeval (AdjoinSimple.gen k x) q := by
  apply (algebraMap k⟮x⟯ F).injective
  rw [← IsScalarTower.algebraMap_apply, e, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_le_one_of_isIntegral10 (A : Subalgebra k F) {f : F} (hf : IsIntegral A f)
    (P : Place2 k F) (hP : ∀ a ∈ A, P.1 a ≤ 1) : P.1 f ≤ 1 := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring]
    exact hf
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨P.1.valuationSubring, fun a ha => hP a ha⟩

variable {x : F} (hx : IsSeparatingElement k x)
include hx

theorem isIntegral_adjoin_iff_valuation_nonneg (f : F) :
    IsIntegral (Algebra.adjoin k {x}) f ↔ ∀ P : Place2 k F, 0 ≤ P.ord2 x → 0 ≤ P.ord2 f := by
  constructor
  · intro hf P hP
    rw [Place2.order_nonneg_iff_valuation_le_one2] at hP ⊢
    refine valuation_le_one_of_isIntegral10 _ hf P fun a ha => ?_
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact valuation_aeval_le_one4 P hP q
  · intro h
    refine isIntegral_of_valuation_bounds _ (fun P hP => ?_)
      ⟨x, Algebra.self_mem_adjoin_singleton k x, hx.1⟩
    rw [← Place2.order_nonneg_iff_valuation_le_one2]
    exact h P ((Place2.order_nonneg_iff_valuation_le_one2 P x).2 (hP x (Algebra.self_mem_adjoin_singleton k x)))


theorem exists_minpoly_coeff_eq_aeval (f : F) (hf : ∀ P : Place2 k F, 0 ≤ P.ord2 x → 0 ≤ P.ord2 f) (i : ℕ) :
    ∃ q : Polynomial k, (minpoly k⟮x⟯ f).coeff i =
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) q := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower (k := k) hx.1
  have hi : IsIntegral k[X] f := isIntegral_polynomial_of_adjoin e ((isIntegral_adjoin_iff_valuation_nonneg hx f).2 hf)
  refine ⟨(minpoly k[X] f).coeff i, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hi, coeff_map]
  exact algebraMap_polynomial_eq_aeval_gen e _

omit hx in
private theorem exists_trace_eq_aeval {t : F} (ht : IsSeparatingElement k t) (L : IntermediateField k F)
    (hL : L = k⟮t⟯) (g : F) (hg : ∀ P : Place2 k F, 0 ≤ P.ord2 t → 0 ≤ P.ord2 g) :
    ∃ q : k[X], (Algebra.trace L F g : F) = aeval t q := by
  subst hL
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower (k := k) ht.1
  have := finite_dimensional_over_parameter ht.1
  have hi : IsIntegral k[X] (Algebra.trace k⟮t⟯ F g) :=
    Algebra.isIntegral_trace (isIntegral_polynomial_of_adjoin e ((isIntegral_adjoin_iff_valuation_nonneg ht g).2 hg))
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine ⟨q, ?_⟩
  change algebraMap k⟮t⟯ F _ = _
  rw [← hq, ← IsScalarTower.algebraMap_apply, e]

theorem exists_trace_eq_aeval_of_bounded_poles (m : ℕ) (f : F) (hf : f ∈ combinedStageValue ((m : ℤ) • (principalDivisorOfFunction k x)⁻)) :
    ∃ q : Polynomial k, q.natDegree ≤ m ∧
      Algebra.trace k⟮x⟯ F f = Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) q := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · exact ⟨0, by simp, by simp⟩
  have x0 : x ≠ 0 := fun h => hx.1 (h ▸ isAlgebraic_zero)
  have hValLower : ∀ P : Place2 k F, -((m : ℤ) * max (-P.ord2 x) 0) ≤ P.ord2 f := fun P => by
    have := (mem_riemann_roch_iff_neg_le_order hfNeZero3).1 hf P
    rwa [Finsupp.smul_apply, smul_eq_mul, show (principalDivisorOfFunction k x)⁻ P = (principalDivisorOfFunction k x P)⁻ from rfl, negPart_def,
      principal_divisor_apply] at this
  have hxi : ∀ P : Place2 k F, P.ord2 x⁻¹ = -P.ord2 x := fun P => by
    simpa using P.order_zpow2 x (-1)
  have e1 : k⟮x⟯ = k⟮x⁻¹⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
  have hsep : IsSeparatingElement k x⁻¹ :=
    ⟨fun c => hx.1 (IsAlgebraic.inv_iff.1 c), by rw [← e1]; exact hx.2⟩
  obtain ⟨q, hq⟩ := exists_trace_eq_aeval hx k⟮x⟯ rfl f fun P hP => by
    have := hValLower P
    rwa [max_eq_right (by omega), mul_zero, neg_zero] at this
  have hValNonneg : ∀ P : Place2 k F, 0 ≤ P.ord2 x⁻¹ → 0 ≤ P.ord2 (f * x ^ (-(m : ℤ))) :=
    fun P hP => by
    have := hValLower P
    rw [hxi] at hP
    rw [P.order_mul3 hfNeZero3 (zpow_ne_zero _ x0), P.order_zpow2, max_eq_left (by omega)] at *
    nlinarith
  obtain ⟨r, hr⟩ := exists_trace_eq_aeval hsep k⟮x⟯ e1 _ hValNonneg
  have hmem : x ^ (-(m : ℤ)) ∈ k⟮x⟯ := zpow_mem (mem_adjoin_simple_self k x) _
  have hTraceEq : (Algebra.trace k⟮x⟯ F (f * x ^ (-(m : ℤ))) : F) =
      x ^ (-(m : ℤ)) * (Algebra.trace k⟮x⟯ F f : F) := by
    have : f * x ^ (-(m : ℤ)) = (⟨_, hmem⟩ : k⟮x⟯) • f := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul]
  rw [hTraceEq, hq] at hr
  refine ⟨q, ?_, ?_⟩
  · rcases eq_or_ne q 0 with rfl | q0
    · simp
    let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
    have hrefl := eval₂_reflect_mul_pow (algebraMap k F) x⁻¹ r.natDegree r le_rfl
    rw [invOf_eq_inv, inv_inv] at hrefl
    have h4 : x ^ (-(m : ℤ)) * aeval x q =
        aeval x (reflect r.natDegree r) * x⁻¹ ^ r.natDegree := by
      rw [hr, aeval_def, ← hrefl, ← aeval_def]
    have key : aeval x (X ^ r.natDegree * q) = aeval x (X ^ m * reflect r.natDegree r) := by
      simp only [map_mul, map_pow, aeval_X]
      rw [zpow_neg, zpow_natCast, inv_pow] at h4
      field_simp at h4 ⊢
      linear_combination h4
    have hPolyEq := transcendental_iff_injective.1 hx.1 key
    have h1 := congrArg natDegree hPolyEq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q0, natDegree_X_pow] at h1
    have h2 := natDegree_mul_le (p := (X : k[X]) ^ m) (q := reflect r.natDegree r)
    have h3 := natDegree_reflect_le (N := r.natDegree) (p := r)
    rw [natDegree_X_pow, max_self] at *
    omega
  · apply (algebraMap k⟮x⟯ F).injective
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hq

end FunctionFields
