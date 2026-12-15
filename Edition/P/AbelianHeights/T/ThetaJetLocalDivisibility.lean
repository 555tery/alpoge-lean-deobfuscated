/- Reading edition
Proves local divisibility from jet comparison. Theta ratio algebras are Noetherian with
continuous elements, divisibility modulo every power of the maximal ideal gives exact
divisibility, and localization equations clear to ring equations.
-/

module
public import P.AbelianHeights.T.ThetaRatioLocalAlgebra
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Filter Asymptotics Topology

variable {g : ℕ}

private theorem theta_ratio_algebra_noetherian (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : ThetaCharacteristic g M) : IsNoetherianRing (thetaRatioAlgebra M τ b) := by
  classical
  refine isNoetherianRing_of_fg ⟨Finset.univ.image (thetaRatio M τ b), ?_⟩
  simp [thetaRatioAlgebra]

private theorem theta_ratio_algebra_continuous (hθ : ThetaSeriesAnalyticity) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {b : ThetaCharacteristic g M}
    (a : thetaRatioAlgebra M τ b) : Continuous (a : thetaNonvanishingSet M τ b → ℂ) := by
  have hcont : ∀ c : ThetaCharacteristic g M, Continuous fun z : Fin g → ℂ => thetaSeries M τ z c :=
    fun c => continuousOn_univ.mp (hθ g M τ hτ c).continuousOn
  obtain ⟨a, ha⟩ := a
  change Continuous a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ((hcont c).comp continuous_subtype_val).div ((hcont b).comp continuous_subtype_val)
      fun z => z.2
  | algebraMap r => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

private theorem dvd_of_dvd_mod_maximal_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (x y : R)
    (h : ∀ k : ℕ, ∃ a : R, x - y * a ∈ IsLocalRing.maximalIdeal R ^ k) : ∃ c : R, x = y * c := by
  let J : Ideal R := Ideal.span {y}
  have hmem : ∀ k : ℕ, (Submodule.Quotient.mk x : R ⧸ J) ∈
      (IsLocalRing.maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ J)) := by
    intro k
    obtain ⟨a, ha⟩ := h k
    have hx : x = (x - y * a) * 1 + y * a := by ring
    rw [hx, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)),
      add_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hMkZero : (Submodule.Quotient.mk x : R ⧸ J) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero J).mp hMkZero)
  exact ⟨c, by rw [← hc, mul_comm]⟩

private theorem exists_mul_eq_of_localization_eq {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsPrime] (x y : A) (c : Localization.AtPrime p)
    (hc : algebraMap A (Localization.AtPrime p) x = algebraMap A (Localization.AtPrime p) y * c) :
    ∃ u v : A, u ∉ p ∧ x * u = y * v := by
  obtain ⟨⟨v, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  dsimp only at hc
  have hrel : algebraMap A (Localization.AtPrime p) (x * u) =
      algebraMap A (Localization.AtPrime p) (y * v) := by
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hrel
  refine ⟨u * w, v * w, fun hmem => ?_, by linear_combination hw⟩
  rcases ‹p.IsPrime›.mem_or_mem hmem with hu | hw'
  · exact u.2 hu
  · exact w.2 hw'

theorem local_divisibility_from_jet_comparison : localDivisibilityFromJetComparison := by
  intro hθ g M τ hτ b z₀ hzZero s t ⟨H, hH, hHSpec⟩
  have := theta_ratio_algebra_noetherian M τ b
  have hIsBigO : (fun z : thetaNonvanishingSet M τ b => (t : thetaNonvanishingSet M τ b → ℂ) z) =O[𝓝 z₀]
      (fun _ => (1 : ℝ)) :=
    ((theta_ratio_algebra_continuous hθ hτ t).tendsto z₀).isBigO_one ℝ
  have hApprox : ∀ k : ℕ, ∃ a : ThetaRatioLocalRing M τ b z₀,
      algebraMap (thetaRatioAlgebra M τ b) (ThetaRatioLocalRing M τ b z₀) s -
        algebraMap (thetaRatioAlgebra M τ b) (ThetaRatioLocalRing M τ b z₀) t * a ∈
        IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ k := by
    intro k
    obtain ⟨a, ha⟩ := hzZero.2 H hH k
    have hDiffBigO : (fun z : thetaNonvanishingSet M τ b => ((s - t * a : thetaRatioAlgebra M τ b) :
        thetaNonvanishingSet M τ b → ℂ) z) =O[𝓝 z₀]
        (fun z : thetaNonvanishingSet M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) := by
      have hMul := hIsBigO.mul ha
      simp only [one_mul] at hMul
      refine hMul.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [hHSpec] with z hz
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply, hz]
      ring
    refine ⟨algebraMap (thetaRatioAlgebra M τ b) (ThetaRatioLocalRing M τ b z₀) a, ?_⟩
    rw [← map_mul, ← map_sub]
    exact hzZero.1 k (s - t * a) hDiffBigO
  obtain ⟨c, hc⟩ := dvd_of_dvd_mod_maximal_pow _ _ hApprox
  obtain ⟨u, v, hu, huv⟩ := exists_mul_eq_of_localization_eq _ s t c hc
  exact ⟨u, v, fun h => hu (RingHom.mem_ker.mpr h), huv⟩

end ArithmeticCore.AbelianHeights2
