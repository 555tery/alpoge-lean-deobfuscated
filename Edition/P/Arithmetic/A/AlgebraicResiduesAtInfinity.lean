/- Reading edition
Removes powers of the first variable from a polynomial relation and uses valuation
integrality to obtain an algebraic residue for a scaled coordinate at infinity.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions
public import P.Arithmetic.A.AlgebraicResiduesOfIntegralRoots
public import P.Arithmetic.G.GenericFiberEvaluationInjectivity
public import P.Arithmetic.P.PolynomialRelationForScaledCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace AlgebraicResidueAtInfinity

theorem map_aeval_aeval4 {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (k : A →ₐ[R] B) (a b : A) (p : R[X][X]) :
    k (aevalAeval a b p) = aevalAeval (k a) (k b) p := by
  have : k.comp (aevalAeval a b) = aevalAeval (k a) (k b) := by
    apply (aevalAevalEquiv R B).symm.injective
    simp
  exact DFunLike.congr_fun this p

theorem transcendental_of_not_mem_valuation_subring {Ω : Type} [Field Ω] [Algebra E Ω] (O : ValuationSubring Ω)
    (hE : ∀ c : E, algebraMap E Ω c ∈ O) {x : Ω} (hx : x ∉ O) : Transcendental E x := by
  intro halg
  have hO : IsIntegral O x := by
    simpa using halg.isIntegral.map_of_comp_eq (T := O) ((algebraMap E Ω).codRestrict O hE)
      (RingHom.id Ω) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hO
  exact hx (hy ▸ y.2)

theorem ring_hom_eq_on_adjoin_singleton {Ω : Type} [Field Ω] (f : BivariateRatPolynomial) (j k : E →+* Ω) (h : j (ι f) = k (ι f))
    (c : E) (hc : c ∈ ℚ⟮ι f⟯) : j c = k c := by
  have hle : (ℚ⟮ι f⟯).toSubfield ≤ j.eqLocusField k := by
    refine IntermediateField.adjoin_le_subfield (F := ℚ) (S := {ι f}) ?_ ?_
    · rintro _ ⟨q, rfl⟩
      change j _ = k _
      simp
    · simpa using h
  exact hle hc

theorem exists_relation_not_dvd_C_X {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (R : K[X][X]) (hR : R ≠ 0)
    (t w : Ω) (ht : t ≠ 0) (h : aevalAeval t w R = 0) :
    ∃ R' : K[X][X], ¬ C X ∣ R' ∧ aevalAeval t w R' = 0 := by
  have hp : Prime (C X : K[X][X]) := Polynomial.prime_C_iff.mpr Polynomial.prime_X
  obtain ⟨n, R', hR', rfl⟩ := WfDvdMonoid.max_power_factor' hR hp.not_isUnit
  refine ⟨R', hR', ?_⟩
  rw [map_mul, map_pow, aevalAeval_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

end AlgebraicResidueAtInfinity

open AlgebraicResidueAtInfinity in
theorem algebraic_residue_at_infinity : AlgebraicResidueAtInfinity := by
  intro f φ hm hd hφ Ω _ _ _ _ O x ρ hE hx hρ
  have hxE : Transcendental E x := transcendental_of_not_mem_valuation_subring O hE hx
  have hinj := generic_fiber_aeval_aeval_injective f hd x ρ hxE hρ
  let j : E →+* Ω := IsFractionRing.lift (g := (aevalAeval (R := ℚ) x ρ).toRingHom) hinj
  have hj : ∀ g, j (ι g) = aevalAeval x ρ g := fun g => IsFractionRing.lift_algebraMap _ _
  have hjSpec : ∀ c ∈ ℚ⟮ι f⟯, j c = algebraMap E Ω c :=
    ring_hom_eq_on_adjoin_singleton f j (algebraMap E Ω) (by rw [hj, hρ])
  have hjAux4 : j (ι (C X)) = x := by rw [hj, aevalAeval_X]
  have hApprox : IsGenericPlaceAtInfinity f (O.comap j) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [ValuationSubring.mem_comap, hjSpec c hc]; exact hE c
    · rw [ValuationSubring.mem_comap, hjAux4]; exact hx
  have hw : aevalAeval x ρ φ / x ∈ O := by
    have := hφ _ hApprox
    rwa [ValuationSubring.mem_comap, map_div₀, hj, hjAux4] at this
  obtain ⟨R, hRBound, hR⟩ := exists_relation_inv_x_phi_div_x f φ hm hd
  let isAction_right : E →ₐ[ℚ⟮ι f⟯] Ω := { j with commutes' := fun c => hjSpec c c.2 }
  have hRAux10 : aevalAeval x⁻¹ (aevalAeval x ρ φ / x) R = 0 := by
    have := congrArg isAction_right hR
    have h1 : isAction_right (ι (C X))⁻¹ = x⁻¹ := by
      change j _ = _
      rw [map_inv₀, hjAux4]
    have h2 : isAction_right (ι φ / ι (C X)) = aevalAeval x ρ φ / x := by
      change j _ = _
      rw [map_div₀, hj, hjAux4]
    rwa [map_zero, map_aeval_aeval4, h1, h2] at this
  have hx1 : 1 < O.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  obtain ⟨R', hR', hRNonneg2⟩ := exists_relation_not_dvd_C_X R hRBound x⁻¹ _ (inv_ne_zero hx0) hRAux10
  have ht : O.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
  exact exists_algebraic_residue_of_root (K := ℚ⟮ι f⟯) O (fun c => hE c) x⁻¹ _ ht hw R' hR' hRNonneg2

end ArithmeticCore.Deduction2.RationalValues2
