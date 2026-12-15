/- Reading edition
Establishes linear constraints on derivations of specialized coordinates, computes lifted
vector fields on free coordinates and proves nonvanishing of a specialized Jacobian minor.
-/

module
public import P.Consequences.I.InducedDerivationsOnCoordinateField
public import P.Consequences.C.ConstantImagesOfFormalFirstIntegrals

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {polys5 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem sum_deriv_coord_mul_pderiv_eq_zero [CharZero F] (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (coeffMatrix17 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (hConstCoeff8 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (hPhiSpec3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t f))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (hψ : ∀ f, (ψ f : FormalFractionField F d) = algebraMap _ (FormalFractionField F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, IsRegularFraction x w (Q i))
    (hAnnihilate2 : ∀ i j, ∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables) (formalCoordinateField Φ w indexedWittVariables)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, isRegularAt_coordinate (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).pderiv2 hx hw0 hShiftX3 hw t⟩ = 0 := by
  have hsum := derivation_map_regular_fraction hx hw0 hShiftX3 hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    map_eq_constantCoeff_of_annihilated indexedWittVariables coeffMatrix17 Φ hConstCoeff8 hPhiSpec3 ψ hψ ⟨Q i, hQ i⟩ fun j => hAnnihilate2 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem lifted_deriv_free_coord_eq_coeff (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (coeffMatrix17 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, IsRegularFraction x w (coeffMatrix17 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables) (formalCoordinateField Φ w indexedWittVariables))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      isRegularAt_sum_mul (hcU j) fun t =>
        (mem_regular_subalgebra_iff.mp f.2).pderiv2 hx hw0 hShiftX3 hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, isRegularAt_coordinate (t : ι)⟩) = ψ ⟨coeffMatrix17 j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, coeffMatrix17 j s * MvPowerSeries.pderiv s (w t) = coeffMatrix17 j t
  have hPartial2 : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [hShiftX3 t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [hPartial2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem specialized_jacobian_det_ne_zero (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, IsRegularFraction x w (Q i))
    (hQMu : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).pderiv2 hx hw0 hShiftX3 hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (regularSubalgebra x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).pderiv2 hx hw0 hShiftX3 hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (regularSubalgebra x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact hQMu
  have hNonzero : ψ M.det ≠ 0 := by
    intro h0
    have hinv : IsRegularFraction x w (M.det : MvPowerSeries T F)⁻¹ := IsRegularFraction.inv2 hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : regularSubalgebra x w →+* formalCoordinateField Φ w indexedWittVariables).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end ArithmeticResults.GeneratedCotangent2
