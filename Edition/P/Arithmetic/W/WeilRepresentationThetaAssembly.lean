/- Reading edition
Computes the tensor action of the T matrix under a Weil-type representation as
multiplication by a quadratic character, and combines transformation laws into the main
theta statement.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ThetaTransformationAssembly

variable {p : ℕ} [Fact p.Prime]

theorem prod_scaledAddChar_sq (x : Fin 3 → ZMod p) :
    ∏ i, scaledAddChar (1 * 1 * x i ^ 2) = scaledAddChar (x ⬝ᵥ x) := by
  unfold scaledAddChar
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem tensorAction_T (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : IsWeilRepresentation ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      scaledAddChar (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have hAux2 : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have hZeroAux : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have hPair2 : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, hSizeBound6⟩ := hρ.2.2.2 g hAux2
  have hc1 : c = 1 := hc hZeroAux
  have hentry : ∀ a b, ρ g a b = if b = a then scaledAddChar (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [hSizeBound6, hc1, hZeroAux, hPair2, one_mul, one_mul]
  unfold tensorAction
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [prod_scaledAddChar_sq]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end ThetaTransformationAssembly

theorem theta_transformation_assembly : ThetaEtaAssembly := by
  intro hT hS hComp9 exists_point_and_period hValExists p n s k _ κ ρ hp hType hThreshold6 hρ
  refine ⟨?_, hComp9 p n s k κ hp hType hThreshold6⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType hThreshold6 hρ
  have hLocal34 := hValExists p k ρ (fun x τ => etaTwist κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact hLocal34 γ x τ
  · obtain ⟨x, τ, hx⟩ := exists_point_and_period p n κ hp hType.1 hThreshold6
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType hThreshold6 τ x, ThetaTransformationAssembly.tensorAction_T ρ hρ]
  · intro x τ
    exact hC τ x

end ArithmeticCore.ExtendedVars.RationalPlaces
