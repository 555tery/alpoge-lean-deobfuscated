/- Reading edition
Uses differential basis data for a positive multiple to show that derivations annihilating
a determining family also annihilate every frame coordinate.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.B.BoundedCoordinatesForPointMultiples
public import P.Consequences.D.DerivationCriteriaForBoundedRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction

theorem derivation_eta_eq_zero_of_vanish (S : ProductCompatibility) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {point8 : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.SpecialisationSubgroupData g₁ point8 o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {compositeMap : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.DifferentialBasisData g₂ θ (R • point8) o' compositeMap C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (hDerivZero11 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := AlgebraicCriterion.is_algebraic_of_deriv_vanishing (E := S.E) (fun idx33 : Fin N × Fin (S.r + 1) => y idx33.1 idx33.2) c
      fun D' hD' => by rw [hDerivZero11 D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨idx33, rfl⟩
        exact hD idx33.1 idx33.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.logDerivative D point8 b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [Scaling2.log_derivative_nsmul] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v hWitness
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 hWitness
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.logDerivative D'' point8 = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [Scaling2.log_derivative_nsmul, Pi.smul_apply, nsmul_eq_mul] at h
      have hRAux10 : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.mapColumn D (AlgebraicCriterion.kernel_inclusion_base_change Γ.lam Ψ.lam himp _ hΓ) l

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
