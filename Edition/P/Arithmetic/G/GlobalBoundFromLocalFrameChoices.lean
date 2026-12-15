/- Reading edition
Combines local choices of bounded frames with a uniform bound on their logarithmic sums to
obtain a global estimate with a factorial error.
-/

module
public import P.Arithmetic.P.PairInequalityFrames
public import P.Arithmetic.S.SummingLocalLogarithmicBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.PairInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem finsum_le_of_local_frame_bounds (hPL : ProductFormulaProperties) (hG : Good G) (hS : Size2.BoxEstimates G) (hC : BoundedAlgebraicElementCount G)
    (hP : PairBounded2 g P T) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F)
    (hz : ContainsAlgebraicElementsOfSize (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      placeLogSum (fun u : frames g P T => z.val (P.logJacobian2 u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : IndexSet F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : IndexSet F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize2 g (P.x ∘ T) (u i)) ∧ P.logJacobian2 u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + Real.log (w.bound (factorialPNat g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (frames_finite_and_card_le hG hC hP).1.to_subtype
  choose c hc using h
  let c' : IndexSet F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have hVal2 := fun β : frames g P T => frame_values_ne_zero hG hS hP hD β.2 z hz
  have key := finsum_le_place_log_sum_add_error hPL (fun u : frames g P T => z.val (P.logJacobian2 u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (hVal2 β).2) (fun β i => (hVal2 β).1 i) c'
    (factorialPNat g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((factorialPNat g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end ArithmeticCore.Complete2.PairInequalityTransfer
