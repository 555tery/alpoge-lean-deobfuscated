/- Reading edition
Constructs pairs from nonzero generating coordinates, identifies their logarithmic
Jacobians and transfers place identities and rational place facts between the two
formulations.
-/

import P.GeometricBounds.Q.QuantitativeConeHeightAssembly
import P.Arithmetic.P.PairHeightTransferPreliminaries

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open StatementData MvPolynomial NumberField ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

variable {n r : ℕ}

abbrev DifferentialField.toPair2 (X : DifferentialField n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  auxProof := top
  n := n
  shiftDerivation := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : DifferentialField n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem DifferentialField.to_pair_size_and_coordinate_conditions (hT : x ∘ T = X.τ) {s : ℕ} (h : X.StructuralData s x) :
    PairBounded2 s (X.toPair2 x h₀ hx top) T ∧ ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (X.toPair2 x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem DifferentialField.to_pair_log_jacobian_eq (u : Fin n → X.K) : (X.toPair2 x h₀ hx top).logJacobian2 u = placeVolumeSum X.D u :=
  (Matrix.det_transpose _).symm
end

theorem two_mul_add_two_le_iterate_two {G : ℕ → ℕ} (hG : Good G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.add_two_le_growth s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.val_add_le h₁ h₁
  omega

theorem BoundedGeneratingCoordinates.exists_generating_tuple (present : BoundedGeneratingCoordinates) (X : DifferentialField n) {s : ℕ} (hs : HasBoundedFieldGenerators s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.StructuralData (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : IndexSet E)

theorem norm_eq3 : Complete2.IndexSet.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem logNorm_eq : Complete2.IndexSet.logNorm2 w = w.logNorm2 := by cases w <;> rfl

theorem endpoint_bound_eq_overlap_integrals (N : ℕ+) : Complete2.IndexSet.bound w N = w.bound N := by
  rw [Complete2.IndexSet.bound, IndexSet.bound, norm_eq3]

theorem complete_non_unit_log_norm_eq (u : ι → E) : Complete2.nonUnitLogNorm w u = w.nonUnitLogNorm u := by
  rw [Complete2.nonUnitLogNorm, IndexSet.nonUnitLogNorm, norm_eq3, logNorm_eq]

omit [NumberField E] in
theorem val_eq_measure (z : ScaledPoint K E) : (⟨z.A, z.φ⟩ : RationalPoint2 K E).val = z.val := rfl

theorem complete_factorial_eq : Complete2.factorialPNat = factorialPNat := rfl
end

theorem rational_places_facts_of_complete (h : Complete2.ProductFormulaProperties) : ProductFormulaProperties := fun F _ _ => by
  simpa only [norm_eq3, logNorm_eq, endpoint_bound_eq_overlap_integrals] using h F

end ArithmeticCore.MilnorWood2.Cone
