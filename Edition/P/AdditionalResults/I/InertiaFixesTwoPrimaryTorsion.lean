/- Reading edition
Shows that inertia above a suitable bound fixes any prescribed finite set of algebraic
numbers and, under the uniformization hypotheses, all two-primary torsion points.
-/

import P.AdditionalResults.I.InertiaThresholdMonotonicity
import P.AdditionalResults.F.FiniteWitnessForNumberFieldStabilizer
import P.AdditionalResults.C.CoprimeFactorPowerDivisibility
import P.AdditionalResults.A.AbstractThetaCharacterAndTorsionPhase
import P.AdditionalResults.A.AlmostEverywhereInertiaContainment
import P.AdditionalResults.P.PresentationImageTorsion
import P.AdditionalResults.Q.QuotientActionLiftAndTwoTorsion

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A B C : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A}

theorem exists_bound_inertia_fixes_finset [NumberField K] (Y : Finset AlgNumbers) :
    ∃ m, ∀ g : absoluteGaloisGroup K, InertiaAbove m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finite_places_inertia_not_le (N := (AbelianVarietyArithmetic.Invariant2 (Y : Set AlgNumbers)).comap (absoluteGaloisGroup K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : FinitePlace6 K => (exists_padic_embedding_above w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : CoordinateRankEmbedding (ArithmeticAuxiliaries.embeddingPrime (e.comp (algebraMap K AlgNumbers))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).place_divides_iff_prime_dvd _).1 ((E.place_divides_iff_prime_dvd p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem TorsionUniformization.commutant_bound_of_pow_sub (h : TorsionUniformization A X π) (σ : absoluteGaloisGroup K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := exists_ne_zero_smul_map_eq_zero h a
  obtain ⟨a', e⟩ := h.jet_block_map_eq_top (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem TorsionUniformization.eq_zero_of_zsmul_eq_zero (h : TorsionUniformization A X π) {j : ℕ} {P : Hypotheses.GeometricPoint2 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.jet_block_map_eq_top P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem TorsionUniformization.exists_two_power_torsion_fixed [NumberField K] [NumberField M] (h : TorsionUniformization A X π) : ∃ m, ∀ σ : absoluteGaloisGroup K, InertiaAbove m σ.1 →
    ∀ (j : ℕ) (P : Hypotheses.GeometricPoint2 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := AbelianVarietyArithmetic.GeometricPoint2.exists_finset_for_field_stabilizer M
  obtain ⟨m₁, h₁⟩ := exists_bound_inertia_fixes_finset (K := K) S
  obtain ⟨m₂, h₂⟩ := X.mollify.exists_two_power_torsion_fixed
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := ThetaArithmetic.T.CoprimePowerDivisibility.coordinateSubmodule (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.eq_zero_of_zsmul_eq_zero p
  let D : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine map_eq_zero_on_two_power_torsion π D hc d (exists_nsmul_preimage (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.commutant_bound_of_pow_sub σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : absoluteGaloisGroup M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (inertiaAbove_of_le i (le_max_left ..)))⟩, rfl⟩
  have u := h.is_galois_of_algebraic_alg_closed γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ inertiaAbove_of_le i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end diagonalEqualizer.stepFiber

end
