/- Reading edition
Shows that evaluation is unchanged under renaming parameters into a larger variable set
and derives, from the monic remainder criterion, that root-conditioned vanishing
statements are cut out by bounded integer equations.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfaces
public import P.Arithmetic.P.ProjectiveChartCoefficientSplitting
public import P.Arithmetic.P.PolynomialSizeArithmetic
public import P.Arithmetic.R.RootDifferenceSystemSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic

namespace RootConditions

theorem evalCoeffPoly_rename_inl {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      evalCoeffPoly c t θ W := by
  unfold evalCoeffPoly
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [evaluationHom2]) (fun i => ?_)
  cases i <;> simp [evaluationHom2]

theorem sized_of_univariate_coefficient_bound {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : UnivariateCoefficientBound b F) :
    Sized2 b b F := h

end RootConditions

open RootConditions in
theorem root_condition_definable : rootCriterionGivesDefinable := by
  intro _ γ ι s b W D P hW hWBound hWCoeff hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with hWPrime2
  have hW' : W'.Monic := hW.map _
  have hNatDegEq : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have hWPrimeBound : Sized2 b b W' := by
    refine ⟨natDegree_map_le.trans hWBound.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily.RootDifferenceSystemSizeBound.bounded_rename_of_injective32 hinj (hWBound.2 k)
  have hsF : Sized2 b ((b + 2) ^ 4) F := by
    have h1 := sized_mul (sized_of_univariate_coefficient_bound hWCoeff) (sized_of_univariate_coefficient_bound hPb)
    have h2 := sized_pow h1 W'.natDegree
    have hd : W'.natDegree ≤ b := hNatDegEq ▸ hWBound.1
    have h3 := sized_mod_by_monic hW' hWPrimeBound h2
    refine sized_mono h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hMulLe : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := ProjectiveChartBounds.exists_bounded_vanishing_equations F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← UniversalRootVanishing.vanishing_iff_spec_mod_by_monic_zero (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, evalCoeffPoly_rename_inl]
  have hmul : evalCoeffPoly (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      evalCoeffPoly (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        evalCoeffPoly (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [evalCoeffPoly, eval₂_mul]
  rw [hmul]
  constructor
  · intro h hNe30
    by_cases hD : evalCoeffPoly (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h hNe30 hD, mul_zero]
  · intro h hNe30 hD
    exact (mul_eq_zero.mp (h hNe30)).resolve_left hD

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
