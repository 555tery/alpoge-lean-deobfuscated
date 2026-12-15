/- Reading edition
Establishes a lower bound of p(N + 1) for the rank of multiplication by a derivative power
in a quotient of the curve algebra.
-/

import P.Arithmetic.E.ExplicitCurveCongruenceWitnesses
import P.Arithmetic.Q.QuotientCharpolysAndMultiplicationRank

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial
open ArithmeticCore.D hiding CurveDifferentialHypotheses Condition k1_2 wittDen pairedCongruenceClosure differentialNondivisibility CurveDifferentialRankLowerBound existsBoundedNondivisiblePair existsPointwiseNonvanishingPair boundedCongruenceRepresentatives orthonormalColumnBasis_holds

theorem orthonormalColumnBasis_holds : CurveDifferentialRankLowerBound := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.exists_torsion_mul_eval_ne_zero
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let rootBasis := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis rootBasis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis rootBasis
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with hxEq3
  set y : AdjoinRoot G := AdjoinRoot.mk G (coeffwiseDerivative2 G ^ p) with hyDef2
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * coeffwiseDerivative2 G) ^ p) with hwEq3
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeffwiseDerivative2 G)) with hPhiDef
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [hwEq3, hxEq3, hyDef2, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hDeltaNeZero : Δ ≠ 0 := by
    intro h
    have := hA.degree_lt_norm_natDegree
    rw [h, natDegree_zero] at this
    omega
  have hPhiNeZero : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hxEq3, map_pow, map_pow, ← hA.norm]
  have hNormWEq : Algebra.norm K[X] w = Φ ^ p := by rw [hwEq3, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ hDeltaNeZero hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hNormWEq
    exact pow_ne_zero _ hPhiNeZero hNormWEq.symm
  obtain ⟨hfx, hXAux⟩ := exists_nonzero_base_multiple (K := K) rootBasis hx0
  obtain ⟨hfw, hWAux⟩ := exists_nonzero_base_multiple (K := K) rootBasis hw0
  set J := Ideal.span {x, w} with hJDef2
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have hSpanWLeJ : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := finite_quotient_of_ideal_le hxJ
  have hCharpolyDvdDeltaPow : (mulXEnd K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (quotient_charpoly_dvd hxJ).trans (hnx ▸ hXAux.dvd)
  have hCharpolyDvdPhiPow : (mulXEnd K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (quotient_charpoly_dvd hSpanWLeJ).trans (hNormWEq ▸ hWAux.dvd)
  set γ := gcd Δ Φ with hGammaDef2
  have hGammaNeZero : γ ≠ 0 := fun h => hDeltaNeZero ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd hPhiNeZero
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have hDeltaFactor : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' hGammaNeZero (gcd_dvd_left Δ Φ)).symm
  have hPhiFactor : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' hGammaNeZero (gcd_dvd_right Δ Φ)).symm
  have hGammaPowBezout : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [hDeltaFactor, hPhiFactor]
    linear_combination (-(γ ^ p)) * hαβ
  have hCharpolyDvdGammaPow : (mulXEnd K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    hGammaPowBezout ▸ dvd_add (dvd_mul_of_dvd_right hCharpolyDvdDeltaPow α) (dvd_mul_of_dvd_right hCharpolyDvdPhiPow β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (mulXEnd K _), ← natDegree_pow]
    exact natDegree_le_of_dvd hCharpolyDvdGammaPow (pow_ne_zero _ hGammaNeZero)
  have hDegLt5 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (mulXEnd K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hXAux)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with hLDef
  let quotientMap : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have hJLeKer : J.restrictScalars K ≤ LinearMap.ker quotientMap := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ quotientMap hJLeKer ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hFinrankLe := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end ArithmeticCore.EffectiveDiophantineBounds
