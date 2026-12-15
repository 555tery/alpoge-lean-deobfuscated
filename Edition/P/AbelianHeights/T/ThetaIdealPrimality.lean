/- Reading edition
Proves that polynomial expressions in theta functions are holomorphic along complex lines
and uses this differentiability to deduce that the ideal of algebraic theta relations is
prime.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Filter Topology

private theorem differentiable_eval_theta_poly_line {g M : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ)
    (hθ : ∀ (c : ThetaCharacteristic g M) (z w : Fin g → ℂ),
      Differentiable ℂ fun t : ℂ => thetaSeries M τ (z + t • w) c)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z w : Fin g → ℂ) :
    Differentiable ℂ fun t : ℂ =>
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => thetaSeries M τ z c) P (z + t • w) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add, Pi.add_apply]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, Pi.mul_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hp.mul (hθ n z w)

public theorem theta_ideal_prime_of_differentiable : thetaIdealPrimeOfDiff := by
  intro hθ g M L _ i τ hτ
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => thetaSeries M τ z c) with hφ
  have hPolyEval : ∀ (P : MvPolynomial (ThetaCharacteristic g M) L) (z w : Fin g → ℂ),
      Differentiable ℂ fun t : ℂ => φ P (z + t • w) :=
    differentiable_eval_theta_poly_line i τ (fun c z w => hθ g M τ hτ c z w)
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (ThetaCharacteristic g M) L) ∈ thetaRelationIdeal L i τ M := by
      rw [htop]; exact Submodule.mem_top
    have h2 : φ 1 = 0 := RingHom.mem_ker.mp h1
    have h3 := congrFun h2 0
    simp at h3
  · intro P Q hPQ
    have hPQ' : φ P * φ Q = 0 := by
      rw [← map_mul]; exact RingHom.mem_ker.mp hPQ
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hP, hQ⟩ := hcon
    have hP' : φ P ≠ 0 := fun h => hP (RingHom.mem_ker.mpr h)
    have hQ' : φ Q ≠ 0 := fun h => hQ (RingHom.mem_ker.mpr h)
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hP'
    obtain ⟨z₁, hz₁⟩ := Function.ne_iff.mp hQ'
    set p : ℂ → ℂ := fun t => φ P (z₀ + t • (z₁ - z₀)) with hp
    set q : ℂ → ℂ := fun t => φ Q (z₀ + t • (z₁ - z₀)) with hq
    have hpd : Differentiable ℂ p := hPolyEval P z₀ (z₁ - z₀)
    have hqDiff : Differentiable ℂ q := hPolyEval Q z₀ (z₁ - z₀)
    have hp0 : p 0 ≠ 0 := by simpa [hp] using hz₀
    have hqOneNe : q 1 ≠ 0 := by simpa [hq] using hz₁
    have hpq : ∀ t, p t * q t = 0 := fun t => by
      have := congrFun hPQ' (z₀ + t • (z₁ - z₀))
      simpa [hp, hq] using this
    have hpEventuallyNe : ∀ᶠ t in 𝓝 (0 : ℂ), p t ≠ 0 :=
      hpd.continuous.continuousAt.eventually_ne hp0
    have hQEventuallyZero : q =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [hpEventuallyNe] with t ht
      exact (mul_eq_zero.mp (hpq t)).resolve_left ht
    have han : AnalyticOnNhd ℂ q Set.univ := fun t _ => hqDiff.analyticAt t
    have hEqOnZero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hQEventuallyZero
    exact hqOneNe (hEqOnZero (Set.mem_univ 1))

end ArithmeticCore.AbelianHeights2
