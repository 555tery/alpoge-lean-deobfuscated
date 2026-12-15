/- Reading edition
Derives the height left tail condition over the algebraic closure from a regular formal
parametrization and normalized vector fields preserving cotangent evaluations.
-/

module
public import P.Consequences.S.SpecializedCoordinateDerivationSpan
public import P.Consequences.K.KaehlerPairingWithFormalCotangentForms
public import P.Consequences.K.KaehlerDimensionFromDualDerivations
public import P.Consequences.B.BaseFieldDimensionFromCoordinates
public import P.Consequences.R.RegularSeriesMapToCoordinateField
public import P.Consequences.S.SpecializedCoordinateFieldRelations
public import P.Consequences.S.SpecializationOfCoordinateRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

theorem heightLeftTail_of_formal_cotangent {k : Type} [Field k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzEq : z o = 1) {ι : Type} [Fintype ι]
    (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) (indexedWittVariables : Fin (r + 1) → ι) (baseIndex12 : ι) (hxc : ∀ l, x (indexedWittVariables l) = z l)
    (hcov : ∀ i, i = baseIndex12 ∨ ∃ l, i = indexedWittVariables l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12))
    (hwo : w (indexedWittVariables o) = 1) (hRho2 : ∀ i, aeval (fun l => w (indexedWittVariables l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (coeffMatrix17 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, IsRegularFraction x w (coeffMatrix17 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (hConstCoeff8 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (hPhiSpec3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, IsRegularFraction x w (Q i))
    (hAnnihilate2 : ∀ i j, ∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (hQMu : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, coeffMatrix17 j t * formalCotangentEntry ω o w indexedWittVariables (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, coeffMatrix17 i t * MvPowerSeries.pderiv t (∑ t', coeffMatrix17 j t' * formalCotangentEntry ω o w indexedWittVariables a t') = 0) :
    ω.HasFullRankDifferentialModel fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_regular_map_to_coordinate_field hw0 indexedWittVariables baseIndex12 hcov hwBase Φ hConstCoeff8
  obtain ⟨Θ, hΘ⟩ := exists_coordinate_field_derivations hx hw0 hShiftX3 hw indexedWittVariables coeffMatrix17 hcU Φ hPhiSpec3 ψ hψ
  have hSpan := specialized_derivation_eq_sum ω o hx hw0 hShiftX3 hw indexedWittVariables C coeffMatrix17 hcU Φ hConstCoeff8 hPhiSpec3 ψ hψ
    Θ hΘ Q hQ hAnnihilate2 hQMu P hP
  have hNondeg := kaehler_pairing_eq_map_formal_sum ω o hx hw0 hShiftX3 hw indexedWittVariables coeffMatrix17 hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables)
        (ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [hNondeg]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := injective_pi_liftKaehler_of_span Θ hSpan
  have hfin := finrank_kaehler_of_dual_derivations Θ hSpan (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables)) := by
    intro a j
    rw [LinearMap.pi_apply, hNondeg, map_eq_constantCoeff_of_annihilated indexedWittVariables coeffMatrix17 Φ hConstCoeff8 hPhiSpec3 ψ hψ
      ⟨_, isRegularAt_sum_mul (hcU j) fun t => isRegularAt_formalCotangentEntry ω o hx hw0 hShiftX3 hw indexedWittVariables a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have homogeneous_eq_span_variable_pow := finrank_span_of_base_field_coords (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, formalCoordinateField Φ w indexedWittVariables, inferInstance, inferInstance,
    fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩, by simp [hzEq],
    map_normalized_coordinate_eq_one indexedWittVariables o hwo Φ ψ, adjoin_mapped_coordinates_eq_top indexedWittVariables Φ ψ hψ,
    aeval_mapped_coordinates_eq_zero indexedWittVariables hRho2 Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, homogeneous_eq_span_variable_pow.trans hfin.symm⟩
  exact eval_normalized_eq_zero_of_map_eq_zero hw0 indexedWittVariables z o hzEq hxc Φ hConstCoeff8 ψ hψ G hG

end ArithmeticResults.GeneratedCotangent2
