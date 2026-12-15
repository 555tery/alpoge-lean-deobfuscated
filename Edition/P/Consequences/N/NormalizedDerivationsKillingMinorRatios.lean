/- Reading edition
Constructs derivations represented by formal vector fields that annihilate all minor
ratios and pair with selected cotangent forms as the identity matrix.
-/

module
public import P.Consequences.M.MinorRatioKernelCoordinateLifts
public import P.Consequences.N.NonzeroMinorAfterPairingWithVectors
public import P.Consequences.D.DualCotangentDerivationLifts

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

theorem exists_dual_derivations_killing_ratios {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hZEval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (hScaledEq2 : ∀ a s, e (Z.tripleForm ω a (Z.D s)) = algebraMap _ _ (formalCotangentEntry ω o w indexedWittVariables a (ν s)))
    (hDivBound : ∀ I, e (Z.ratio_const_of_sq_eq ω I₀ I) = algebraMap _ _ (formalMinorRatio ω o w indexedWittVariables ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (formalCotangentMinor ω o w indexedWittVariables ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (hKernelEq : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_const_of_sq_eq ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.ratio_const_of_sq_eq ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (formalMinorRatio ω o w indexedWittVariables ν I₀ (R i))).det ≠ 0) :
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (cLift : Fin d → T → MvPowerSeries T F),
      (∀ j t, IsRegularFraction x w (cLift j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, cLift j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.ratio_const_of_sq_eq ω I₀ I) = 0) ∧
      ∀ i j, Z.tripleForm ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', intCast_mulVec_eq, hcSpec, hV', hEntrySpec2, hRatioZero, hδ⟩ := exists_ratio_kernel_coordinate_lifts ω o Z T polys5 x hx w hw0 hShiftX3 hw
    indexedWittVariables e ν hZEval I₀ hScaledEq2 hDivBound h₀ R C hKernelEq hμ
  obtain ⟨P, hP⟩ := exists_pairing_minor_det_ne_zero
    (fun a t => MvPowerSeries.constantCoeff (formalCotangentEntry ω o w indexedWittVariables a t)) I₀ ν
    (by rw [formalCotangentMinor, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (intCast_mulVec_eq j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, exists_dual_cotangent_derivations ω o Z T polys5 x hx w hw0 hShiftX3 hw indexedWittVariables e I₀ V' intCast_mulVec_eq hcSpec hV' hEntrySpec2
    hRatioZero P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end ArithmeticResults.GeneratedCotangent2
