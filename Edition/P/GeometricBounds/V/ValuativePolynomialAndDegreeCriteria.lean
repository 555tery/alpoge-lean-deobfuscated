/- Reading edition
Characterizes polynomial expressions in a transcendental generator by valuation ring
membership and derives a degree bound from the corresponding condition at infinity.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace valuative_polynomial_degree_criterion

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem exists_polynomial_of_valuation_mem (t : Ω) (ht : Transcendental K t) (htop : IntermediateField.adjoin K {t} = ⊤)
    (x : Ω) (hx : ∀ V : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ V) → t ∈ V → x ∈ V) :
    ∃ P : Polynomial K, Polynomial.aeval t P = x := by
  have hinj : Function.Injective (Polynomial.aeval (R := K) t) :=
    transcendental_iff_injective.mp ht
  let S : Subalgebra K Ω := (Polynomial.aeval t).range
  have : IsIntegrallyClosed S :=
    IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).toRingEquiv
  have : FaithfulSMul S Ω :=
    (faithfulSMul_iff_algebraMap_injective S Ω).mpr Subtype.val_injective
  have : IsFractionRing S Ω := by
    refine IsFractionRing.of_field S Ω fun z => ?_
    have hz : z ∈ IntermediateField.adjoin K {t} := by rw [htop]; trivial
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz
    exact ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, hrs⟩
  have hS : IsIntegrallyClosedIn S Ω :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn Ω).mp inferInstance
  by_contra hNonzero
  push Not at hNonzero
  have hxS : x ∉ S.toSubring := fun h => by
    obtain ⟨P, hP⟩ := h
    exact hNonzero P hP
  have : IsIntegrallyClosedIn S.toSubring Ω := hS
  obtain ⟨V, hSAux3, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxS
  refine hxV (hx V (fun a => hSAux3 ?_) (hSAux3 ?_))
  · exact ⟨Polynomial.C a, by simp⟩
  · exact ⟨Polynomial.X, by simp⟩

end valuative_polynomial_degree_criterion

theorem valuative_polynomial_degree_criterion : RationalFunctionFieldFacts := by
  intro K Ω _ _ _ u hu
  have hinj : Function.Injective (Polynomial.aeval (R := K) u) :=
    transcendental_iff_injective.mp hu
  refine ⟨fun K₀ P hP i => ?_, fun htop f e hf => ?_⟩
  · have : IsScalarTower K₀ K Ω := inferInstance
    have hle : Subfield.closure (insert u (algebraMap K Ω '' K₀)) ≤
        (IntermediateField.adjoin K₀ {u}).toSubfield := by
      refine Subfield.closure_le.mpr ?_
      rintro y (hy | ⟨k, hk, rfl⟩)
      · exact hy ▸ IntermediateField.mem_adjoin_simple_self K₀ u
      · exact IntermediateField.algebraMap_mem _ (⟨k, hk⟩ : K₀)
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K₀ _).mp (hle hP)
    rw [← Polynomial.aeval_map_algebraMap K u r, ← Polynomial.aeval_map_algebraMap K u s] at hrs
    by_cases hs : Polynomial.aeval u (s.map (algebraMap K₀ K)) = 0
    · rw [hs, div_zero, ← map_zero (Polynomial.aeval (R := K) u)] at hrs
      rw [hinj hrs]
      simp
    · have hs' : s.map (algebraMap K₀ K) ≠ 0 := fun h => hs (by rw [h, map_zero])
      have hmul : P * s.map (algebraMap K₀ K) = r.map (algebraMap K₀ K) := by
        apply hinj
        rw [map_mul, hrs, div_mul_cancel₀ _ hs]
      have hP' : P = (r / s).map (algebraMap K₀ K) := by
        rw [Polynomial.map_div, ← hmul, mul_div_cancel_right₀ _ hs']
      rw [hP', Polynomial.coeff_map]
      exact ((r / s).coeff i).2
  · obtain ⟨A, hA⟩ := valuative_polynomial_degree_criterion.exists_polynomial_of_valuation_mem u hu htop f
      (fun V hK huV => (hf V hK).1 huV)
    have hu0 : u ≠ 0 := hu.ne_zero
    have hWitness : Transcendental K u⁻¹ := fun h => hu (by simpa using h.inv)
    have hAdjoinTop19 : IntermediateField.adjoin K {u⁻¹} = ⊤ := by
      refine top_le_iff.mp (htop ▸ IntermediateField.adjoin_simple_le_iff.mpr ?_)
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self K u⁻¹)
    obtain ⟨C, hC⟩ := valuative_polynomial_degree_criterion.exists_polynomial_of_valuation_mem u⁻¹ hWitness hAdjoinTop19
        (f / u ^ e) (fun V hK hvV => by
      by_cases huV : u ∈ V
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem ((hf V hK).1 huV) (pow_mem hvV e)
      · exact (hf V hK).2 huV)
    refine ⟨A, ?_, hA⟩
    by_contra hd
    push Not at hd
    set d := A.natDegree with hDegreeLe
    have : Invertible u := invertibleOfNonzero hu0
    have h1 := Polynomial.eval₂_reflect_mul_pow (algebraMap K Ω) u d A le_rfl
    rw [invOf_eq_inv, ← Polynomial.aeval_def, ← Polynomial.aeval_def, hA] at h1
    have hInjective : Function.Injective (Polynomial.aeval (R := K) u⁻¹) :=
      transcendental_iff_injective.mp hWitness
    have k1_2 : Polynomial.aeval u⁻¹ (Polynomial.reflect d A) = f * u⁻¹ ^ d := by
      rw [← h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
    have k2 : Polynomial.aeval u⁻¹ (C * Polynomial.X ^ (d - e)) = f * u⁻¹ ^ d := by
      rw [map_mul, hC, map_pow, Polynomial.aeval_X, div_eq_mul_inv, ← inv_pow, mul_assoc,
        ← pow_add]
      congr 2
      omega
    have h3 := congrArg (fun p => Polynomial.coeff p 0) (hInjective (k1_2.trans k2.symm))
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le d), Nat.sub_zero,
      Polynomial.coeff_mul_X_pow'] at h3
    simp only [show ¬ d - e ≤ 0 by omega, ite_false] at h3
    have hNonneg : A ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hDegreeLe; omega
    exact hNonneg (Polynomial.leadingCoeff_eq_zero.mp h3)

end ArithmeticCore.MilnorWood2.Cone
