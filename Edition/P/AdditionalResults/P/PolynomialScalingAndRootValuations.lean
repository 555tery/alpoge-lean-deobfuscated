/- Reading edition
Computes coefficients after scaling the polynomial variable and studies an irreducible
polynomial root under denominator lifting and adapted valuation hypotheses.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.D.DerivationBoundsAtDiscreteValuations
import P.AdditionalResults.A.AdaptedValuationsOverSimpleExtensions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.HomogeneousRatioRelation

open Polynomial

theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem root_valuation_relation_of_lifts {ackermannBound2 ValuedField : Type} [Field ackermannBound2] [CharZero ackermannBound2] [Field ValuedField]
    [Algebra ackermannBound2 ValuedField] {σ : ValuedField} (hK : FiniteDimensional (IntermediateField.adjoin ackermannBound2 {σ}) ValuedField)
    (A : Subalgebra ackermannBound2 ValuedField) (hA : A = Algebra.adjoin ackermannBound2 {σ})
    {upperThreshold : Type} [CommRing upperThreshold] [IsDomain upperThreshold] [UniqueFactorizationMonoid upperThreshold]
    (ι : upperThreshold →+* A) (hι : Function.Injective ι)
    (Z : Submonoid upperThreshold) (hDataZ : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : upperThreshold, ι x = ι d * a)
    (P : upperThreshold[X]) (hP : Irreducible P) (hdeg : 1 ≤ P.natDegree) (φ : ValuedField)
    (hφ : aeval φ (P.map ι) = 0) (N : upperThreshold)
    (hN : ∀ (v : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) σ v π →
      0 < v ((ι N : A) : ValuedField) → 0 ≤ v φ) :
    ∃ x y d : upperThreshold, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton ackermannBound2 σ⟩ : A) : ackermannBound2[X] →ₐ[ackermannBound2] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin ackermannBound2 {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have hIotaNeZero : ∀ d : upperThreshold, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have hClearDenominators : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : upperThreshold[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, hDenOneMem, hasDerivAt_weighted_term, leftPoly, hfEq⟩ := hf
      obtain ⟨d2, hDenTwoMem, hDistLe5, rightPoly, hgEq⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem hDenOneMem hDenTwoMem, mul_ne_zero hasDerivAt_weighted_term hDistLe5, C d2 * leftPoly + C d1 * rightPoly, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hfEq, hgEq, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, hdMem5, hd, x, hx⟩ := hlift a
      exact ⟨d, hdMem5, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have hLeadNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have hIotaLeadNeZero : ι P.leadingCoeff ≠ 0 := hIotaNeZero _ hLeadNeZero
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, hMaximal, hle⟩ := Ideal.exists_le_maximal _ hI
    have hMapNotMem : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d hdMem5 hd hmem =>
      hMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hDataZ d hdMem5 hd))
    have hMapNMem : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have hLeadingCoeffMem : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, hSpanEq⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have hMemIffDvd : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← hSpanEq, Ideal.mem_span_singleton]
    have hPiNeZero : π ≠ 0 := by
      rintro h0
      have := (hMemIffDvd _).1 hLeadingCoeffMem
      rw [h0, zero_dvd_iff] at this
      exact hIotaLeadNeZero this
    have hPiPrime : Prime π := (Ideal.span_singleton_prime hPiNeZero).1 (hSpanEq ▸ hMaximal.isPrime)
    have hPiMem7 : π ∈ 𝔭 := (hMemIffDvd π).2 dvd_rfl
    have hNatDegreeMap : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have hLeadCoeffMap : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have hLeadingCoeffIntegral : IsIntegral A (((ι P.leadingCoeff : A) : ValuedField) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [hLeadCoeffMap, Algebra.smul_def] at this
    obtain ⟨j, c, hNotDvd, he⟩ := WfDvdMonoid.max_power_factor hIotaLeadNeZero hPiPrime.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact hNotDvd (dvd_zero π)
    have hcNotMem2 : c ∉ 𝔭 := fun h => hNotDvd ((hMemIffDvd c).1 h)
    have hθ : IsIntegral A ((c : ValuedField) * φ) := by
      have h := adapted_valuation_criterion hK (y := (c : ValuedField) * φ) (by
        intro v π' hValSpec
        have hAn : ∀ x : A, 0 ≤ v (x : ValuedField) := fun x =>
          CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_nonneg_of_mem_adjoin v σ hValSpec.1 hValSpec.2.1 (hA ▸ x.2)
        by_cases hValLt8 : 0 < v (π : ValuedField)
        · have hValPos : 0 < v ((ι N : A) : ValuedField) := by
            obtain ⟨a, ha⟩ := (hMemIffDvd _).1 hMapNMem
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le hValLt8 (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' hValSpec hValPos)
        · have hValPiZero : v (π : ValuedField) = 0 := le_antisymm (not_lt.1 hValLt8) (hAn π)
          have h1 := CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_nonneg_of_integral v A (fun x hx => hAn ⟨x, hx⟩) hLeadingCoeffIntegral
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, hValPiZero, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have hScaleRootsEval : aeval ((c : ValuedField) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A ValuedField) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ hScaleRootsEval
    have hm0 : minpoly A ((c : ValuedField) * φ) ≠ 0 := minpoly.ne_zero hθ
    have hMinpolyDegPos : 0 < (minpoly A ((c : ValuedField) * φ)).natDegree := minpoly.natDegree_pos hθ
    have hMinpolyMonic2 : (minpoly A ((c : ValuedField) * φ)).Monic := minpoly.monic hθ
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, hNatDegreeMap] at this
      omega
    have hsum : (minpoly A ((c : ValuedField) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 hQNeZero, ← hq, natDegree_scaleRoots, hNatDegreeMap]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [coeff_comp_C_mul_X, coeff_scaleRoots, coeff_C_mul, hNatDegreeMap]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hNatDegreeMap]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : ValuedField) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have hCMulXDegree : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, hDenOneMem, hasDerivAt_weighted_term, M, hM⟩ := hClearDenominators ((minpoly A ((c : ValuedField) * φ)).comp (C c * X))
    obtain ⟨d2, hDenTwoMem, hDistLe5, Q, hQ⟩ := hClearDenominators (q.comp (C c * X))
    obtain ⟨d3, hdThreeMem, hd3NeZero, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : ValuedField) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have hMDegEq : M.natDegree = (minpoly A ((c : ValuedField) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (hIotaNeZero d1 hasDerivAt_weighted_term),
        natDegree_comp, hCMulXDegree, mul_one]
    have hQDegEq : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (hIotaNeZero d2 hDistLe5),
        natDegree_comp, hCMulXDegree, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have hqDegZero : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ hd3NeZero))
          rw [natDegree_C] at this; omega
        · have hMNeZero : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at hMDegEq; omega
          have := natDegree_le_of_dvd h' hMNeZero
          omega
      · have hQNeZero2 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, coeff_comp_C_mul_X] at h5
          exact mul_ne_zero (hIotaNeZero d2 hDistLe5)
            (mul_ne_zero (leadingCoeff_ne_zero.2 hQNeZero) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h hQNeZero2
        omega
    have hqCoeffZero : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, hLeadCoeffMap, eq_C_of_natDegree_eq_zero hqDegZero, leadingCoeff_mul,
        hMinpolyMonic2.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have hCoeffMem : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero hqDegZero, coeff_mul_C, hqCoeffZero, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ hLeadingCoeffMem
      rcases hMaximal.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (hMaximal.isPrime.mem_of_pow_mem _ h3) hcNotMem2
    obtain ⟨piDenom, hdPiMem, hPiDenomNeZero, piNumer, hPiSpec⟩ := hlift π
    have hNumerNeZero : piNumer ≠ 0 := by
      rintro rfl
      rw [map_zero] at hPiSpec
      exact mul_ne_zero (hIotaNeZero piDenom hPiDenomNeZero) hPiNeZero hPiSpec.symm
    have hLiftPiMem : ι piNumer ∈ 𝔭 := by rw [hPiSpec]; exact Ideal.mul_mem_left _ _ hPiMem7
    have hExistsPrimeDivisor : ∀ x : upperThreshold, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : upperThreshold, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) hMaximal.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases hMaximal.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, hDvd, hRhoMapMem⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right hDvd p, hRhoMapMem⟩
    obtain ⟨ρ, hρ, hRhoDvd, hRhoMapMem⟩ := hExistsPrimeDivisor piNumer hNumerNeZero hLiftPiMem
    have hRhoDvdCoeff : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (hMemIffDvd _).1 (hCoeffMem n)
      obtain ⟨denomA, hdMem, hdn, numerA, hxn⟩ := hlift a
      have h1 : piDenom * denomA * P.coeff n = piNumer * numerA := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, hPiSpec, hxn]; ring
      have h2 : ρ ∣ (piDenom * denomA) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left hRhoDvd numerA
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply hMapNotMem (piDenom * denomA) (Z.mul_mem hdPiMem hdMem) (mul_ne_zero hPiDenomNeZero hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ hRhoMapMem
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 hRhoDvdCoeff
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, hduMem, hdu, numerU, hxu⟩ := hlift u
  obtain ⟨denomW, hdwMem, hDenomWNeZero, numerW, hxw⟩ := hlift w
  refine ⟨numerU * denomW, numerW * du, du * denomW, Z.mul_mem hduMem hdwMem, mul_ne_zero hdu hDenomWNeZero, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι denomW) * huw

end CyclicIsogenyBounds.X.HomogeneousRatioRelation
