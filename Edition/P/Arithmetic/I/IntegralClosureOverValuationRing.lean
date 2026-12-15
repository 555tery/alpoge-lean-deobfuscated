/- Reading edition
Characterizes the integral closure of a valuation ring adjoined with a transcendental
element through the valuations extending it, using normalized polynomials whose
evaluations are units.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.IntegralClosureOverValuation
open coordinateData.V IsLocalRing Polynomial IntermediateField Module

section ImportedGeneralCase
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem isIntegral_of_monic_coeff_range {B : Type} [CommRing B] [Algebra B L] {x : L} {p : L[X]} (m : p.Monic)
    (e : p.eval x = 0) (c : ∀ n, p.coeff n ∈ Set.range (algebraMap B L)) : IsIntegral B x := by
  have : Nontrivial B := (algebraMap B L).domain_nontrivial
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap B L) p).2 c) m
  exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem isIntegral_of_algebraMap_range {A B : Type} [CommRing A] [Algebra A L] [CommRing B] [Algebra B L]
    (h : ∀ a, algebraMap A L a ∈ Set.range (algebraMap B L)) {x : L} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, m, e⟩ := hx
  exact isIntegral_of_monic_coeff_range (m.map (algebraMap A L)) (by rwa [eval_map]) fun n => by rw [coeff_map]; exact h _

theorem mem_of_isIntegral_of_le3 {C : Subring L} {U : ValuationSubring L} (h : C ≤ U.toSubring) {x : L} (hx : IsIntegral C x) :
    x ∈ U := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_of_algebraMap_range (B := U) (fun a => ⟨⟨a.1, h a.2⟩, rfl⟩) hx)
  exact y.2

theorem aeval_mem_gen4 {R : Subring K} {p : K[X]} (c : ∀ n, p.coeff n ∈ R) : aeval f p ∈ gen R {f} := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebraMap_mem_gen (c i)) (Subring.pow_mem _ (mem_gen_of_mem (Set.mem_singleton f)) _)

theorem mem_integralClosure_top_iff [Algebra K[X] L] (e : ∀ q, algebraMap K[X] L q = aeval f q) {x : L} :
    x ∈ hScaleBound10 (⊤ : Subring K) f ↔ IsIntegral K[X] x := by
  have : gen (⊤ : Subring K) {f} ≤ (algebraMap K[X] L).range :=
    gen_le_iff.2 ⟨fun a _ => ⟨C a, by rw [e, aeval_C]⟩, fun a ha => ⟨X, by rw [e, aeval_X]; exact ha.symm⟩⟩
  exact ⟨isIntegral_of_algebraMap_range fun a => this a.2,
    isIntegral_of_algebraMap_range fun q => ⟨⟨_, aeval_mem_gen4 (p := q) fun _ => trivial⟩, (e q).symm⟩⟩

theorem mem_top_of_mem_integralClosure {x : L} (hx : x ∈ hScaleBound10 W.toSubring f) : x ∈ hScaleBound10 (⊤ : Subring K) f :=
  isIntegral_of_algebraMap_range (fun a => ⟨⟨a.1, gen_mono le_top subset_rfl a.2⟩, rfl⟩) (mem_integralClosureOfGenerator_iff.1 hx)

theorem mem_extensions_of_mem_integralClosure {x : L} (hx : x ∈ hScaleBound10 W.toSubring f) : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V := fun V hV =>
  mem_of_isIntegral_of_le3 (gen_le_iff.2 ⟨fun a ha => (V.above a).2 ha, Set.singleton_subset_iff.2 hV.1⟩) (mem_integralClosureOfGenerator_iff.1 hx)

theorem exists_normalized_scalar_multiple (W : ValuationSubring K) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, (∀ i, (C c * p).coeff i ∈ W) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i)) (by simpa using hp)
  have hInvJNonneg : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [hInvJNonneg]⟩
  by_cases hi : i ∈ p.support
  · rw [← W.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact W.zero_mem

variable (W f) in
structure IsCoverBase (R : ValuationSubring K⟮f⟯) : Prop where
  ex : ∃ V ∈ residualTranscendenceLocus W f, LiesOver3 R V.V
  int : ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → IsIntegral R x

end ImportedGeneralCase

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} {f : L}

theorem cover_inv_eq (h : HypBasicGenerated) (hW : ∀ q : ℚ, (q : K) ∈ W) (f : L) : residualTranscendenceLocus W f⁻¹ = residualTranscendenceLocus W f := by
  have : ∀ x : L, residualTranscendenceLocus W x ⊆ residualTranscendenceLocus W x⁻¹ := fun x V hV => by
    have b := ((h.basic K L W hW).2.2.1 V).2.2.1
    have t := (b x).1 hV
    have x0 : V.reduce2 x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
    refine (b _).2 ?_
    rw [V.reduce_inv3 (V.reduce_ne_zero_iff.1 x0)]
    exact fun c => t (IsAlgebraic.inv_iff.1 c)
  exact (by simpa using this f⁻¹ : residualTranscendenceLocus W f⁻¹ ⊆ residualTranscendenceLocus W f).antisymm (this f)

theorem mem_integralClosure_iff_poles (f : L) : ∀ x, x ∈ hScaleBound10 (⊤ : Subring K) f ↔ ∀ Q : Place2 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 := fun x => by
  refine ⟨fun hx Q hQ => mem_of_isIntegral_of_le3 (U := Q.1.valuationSubring)
    (gen_le_iff.2 ⟨fun a _ => ?_, Set.singleton_subset_iff.2 hQ⟩) (mem_integralClosureOfGenerator_iff.1 hx), fun hx => ?_⟩
  · change Q.1 _ ≤ 1
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    · exact (Q.2.2 a a0).le
  · have := iInf_valuationSubring_superset (s := algebraMap K L '' (⊤ : Subring K) ∪ {f})
    refine this.le (Subring.mem_iInf.2 fun O => ?_)
    rcases eq_or_ne O.1 ⊤ with e | e
    · rw [e]; trivial
    · obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := K) O.1 e fun a => O.2 (.inl ⟨a, trivial, rfl⟩)
      exact (hP x).2 (hx P ((hP f).1 (O.2 (.inr rfl))))

theorem valuation_aeval_eq_one2 (h : HypBasicGenerated) (hW : ∀ q : ℚ, (q : K) ∈ W) {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) (p : K[X])
    (c : ∀ n, p.coeff n ∈ W) {i : ℕ} (hi : p.coeff i = 1) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨-, b, -, b'⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, b'⟩ := b' f hV
  refine ((V.V.valuation_le_one_iff _).2 ((b' p).2 c)).antisymm ?_
  obtain ⟨a, ha⟩ := b (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => t ⟨p, fun z => by simp [z] at hi, e⟩
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := (V.V.valuation_le_one_iff _).2 ((V.above _).2 ((b' _).1 h1 i))
  rw [coeff_C_mul, hi, mul_one, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

variable {R : ValuationSubring K⟮f⟯}

theorem coeff_mem_of_integral_rep (h : HypBasicGenerated) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : IsCoverBase W f R) {p : K[X]} {a : K⟮f⟯}
    (ha : a ∈ R) (e : algebraMap K⟮f⟯ L a = aeval f p) : ∀ n, p.coeff n ∈ W := by
  obtain ⟨V, hV, hR⟩ := g.ex
  exact ((((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p).1 (e ▸ (hR a).2 ha)

theorem mem_integralClosure_iff_top_and_extensions (h : HypBasicGenerated) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : IsCoverBase W f R) :
    ∀ x, x ∈ hScaleBound10 W.toSubring f ↔ x ∈ hScaleBound10 (⊤ : Subring K) f ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V := fun x => by
  refine ⟨fun hx => ⟨mem_top_of_mem_integralClosure hx, mem_extensions_of_mem_integralClosure hx⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower hf
  have one_le_I_two := (mem_integralClosure_top_iff e).1 h1
  have alpha_add_three_le_two_pow_I_two := g.int x h2
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ one_le_I_two
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ alpha_add_three_le_two_pow_I_two
  refine isIntegral_of_monic_coeff_range ((minpoly.monic (one_le_I_two.tower_top (A := K⟮f⟯))).map (algebraMap K⟮f⟯ L))
    (by rw [eval_map_algebraMap, minpoly.aeval]) fun n => ?_
  have c1 : algebraMap K⟮f⟯ L ((minpoly K⟮f⟯ x).coeff n) = aeval f ((minpoly K[X] x).coeff n) := by
    rw [e1, coeff_map, ← IsScalarTower.algebraMap_apply, e]
  have c2 : (minpoly K⟮f⟯ x).coeff n ∈ R := by rw [e2, coeff_map]; exact ((minpoly R x).coeff n).2
  rw [coeff_map, c1]
  exact ⟨⟨_, aeval_mem_gen4 (R := W.toSubring) (coeff_mem_of_integral_rep h hW g c2 c1)⟩, rfl⟩

theorem exists_trace_poly_coeff_mem (h : HypBasicGenerated) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : IsCoverBase W f R) :
    ∀ x ∈ hScaleBound10 W.toSubring f, ∃ p, HasPolynomialTrace f x p ∧ ∀ n, p.coeff n ∈ W := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower hf
  have := finite_dimensional_over_parameter hf
  have one_le_I_two := Algebra.isIntegral_trace (L := K⟮f⟯) ((mem_integralClosure_top_iff e).1 (mem_top_of_mem_integralClosure hx))
  have alpha_add_three_le_two_pow_I_two := Algebra.isIntegral_trace (L := K⟮f⟯) (g.int x (mem_extensions_of_mem_integralClosure hx))
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 one_le_I_two
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 alpha_add_three_le_two_pow_I_two
  have c : algebraMap K⟮f⟯ L (Algebra.trace K⟮f⟯ L x) = aeval f p := by
    rw [← hp, ← IsScalarTower.algebraMap_apply, e]
  exact ⟨p, c, coeff_mem_of_integral_rep h hW g (ha ▸ a.2) c⟩

theorem exists_unit_poly_mul_mem (h : HypBasicGenerated) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : IsCoverBase W f R) :
    ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ residualTranscendenceLocus W f, V.V.valuation (aeval f p) = 1) ∧
      aeval f p * x ∈ hScaleBound10 W.toSubring f := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower hf
  have := finite_dimensional_over_parameter hf
  obtain ⟨q, q0, hq⟩ := ((IsFractionRing.isAlgebraic_iff K[X] K⟮f⟯ L).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨c, hc, i, hi⟩ := exists_normalized_scalar_multiple W q0
  have v := fun V (hV : V ∈ residualTranscendenceLocus W f) => valuation_aeval_eq_one2 h hW hV _ hc hi
  refine ⟨C c * q, v, (mem_integralClosure_iff_top_and_extensions h hW hf g _).2 ⟨(mem_integralClosure_top_iff e).2 ?_, fun V hV =>
    mul_mem ((V.V.valuation_le_one_iff _).1 (v V hV).le) (hx V hV)⟩⟩
  rw [← e, ← Algebra.smul_def, mul_smul]
  exact hq.smul _

end ArithmeticCore.Pipeline.IntegralClosureOverValuation
