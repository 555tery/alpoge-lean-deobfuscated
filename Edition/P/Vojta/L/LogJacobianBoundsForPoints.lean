/- Reading edition
Specializes dual derivation existence to finite bases and transfers logarithmic Jacobian
estimates for ring homomorphisms to the point evaluation formulation.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction
public import P.Vojta.L.LogJacobianSpecializationFramework

@[expose] public section

namespace ArithmeticCore.V.LogJacobianBounds

theorem log_jacobian_det_eq_log_jacobian {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : logJacobianDet d u = logJacobian2 d u :=
  (Matrix.det_transpose _).symm

theorem val_coe {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem finite_dual_of_dual_derivations (h : DualDerivationsExist2) : DualDerivationsExist := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem point_bounds_of_specialization_bounds (h : LogJacobianSpecializationBound) : ArithmeticCore.V.JacobianContractionBound := by
  classical
  intro X K₀ _ _ hFG ι n shiftDerivation T₀ hT B _ u _ hBound
  obtain ⟨ψ, S, G, N, hψ, hS, hSLeG, H⟩ := h X.K X.κ K₀ hFG X.finiteSet X.fg ι n X.s shiftDerivation T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (logJacobianDet shiftDerivation (u a)))), N, hS,
    fun c hc => by simp [hSLeG hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (logJacobianDet shiftDerivation (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [val_coe z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => val_coe z c ▸ hw c hc) a (log_jacobian_det_eq_log_jacobian shiftDerivation (u a) ▸ hBound a)
    have ex : z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a))) = z.φ x := by
      rw [val_coe z ⟨ψ, m₁⟩, val_coe z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← log_jacobian_det_eq_log_jacobian]; rfl))
    have hValEqPhi : z.val (logJacobianDet X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [log_jacobian_det_eq_log_jacobian, ← hy, val_coe]
    exact ⟨e, hValEqPhi ▸ ne, by rw [ex, hValEqPhi]; exact le₁, by rw [ex, hValEqPhi]; exact le₂⟩

end ArithmeticCore.V.LogJacobianBounds
