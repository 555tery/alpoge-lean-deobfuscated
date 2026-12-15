/- Reading edition
Shows the bounded generated basis property is monotone in the size bound and uses it to
establish the trailing coefficient criterion.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.E.EffectiveValuationAndModelConditions
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Arithmetic.T.TrailingCoefficientValuationCriterion

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.Complete2 ArithmeticCore.ProofSteps
    ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace TrailingCoeffCriterion

theorem generatedBasis_mono {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : HasBoundedFieldGenerators2 a g z) : HasBoundedFieldGenerators2 a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => alg_of_size_mono2 h (hw l), hgen⟩

end TrailingCoeffCriterion

open ArithmeticCore.ProofSteps.TrailingCoeffCriterion in
theorem small_derivative_criterion : TrailingCoeffCriterion := by
  intro hSAux5 hRefinement a G G' hEnergy hDescent2 hSA g K _ _ O n z D c hSpan hD hz hc hcs hcSpec hStarEq
  have hG : ShiftChainCondition a G := hEnergy.1
  obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have hQNonneg : Q ≠ 0 := by
    rw [hQ]
    exact fun h => hHNonneg ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hInjOpt, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) g g 0 0
  have hCoeffBound25 : Bounded2 g Q.trailingCoeff := hQ ▸ (hInjOpt H hErrorBound).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hQNonneg
  have hEvalAux17 := trailing_coeff_valuation_lt hz hc hcSpec (hQ ▸ (aeval_option_eq_eval2 z c H).symm.trans hHNonneg2)
  obtain ⟨p, i, hpb, -, hvAux6, hpu⟩ := hSAux5 K O n g z Q.trailingCoeff hz hc0 hCoeffBound25 hEvalAux17
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have hJac : jacobianDet4 D z' = aeval z (pderiv i p) := by rw [hz', (hRefinement K n D z).1 hD i, derivation_aeval_eq_aeval_pderiv hD]
  have hJacUnit : O.valuation (jacobianDet4 D z') = 1 := hJac ▸ hpu
  have hInputNeZero : jacobianDet4 D z' ≠ 0 := fun h => by rw [h, map_zero] at hJacUnit; exact zero_ne_one hJacUnit
  obtain ⟨hzPrime3, D', hD', hchain⟩ := (hRefinement K n D z').2 hInputNeZero
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have hg1LeG : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.arithmetic_bounds_le_next_iterate (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have hgOneLeGPrime : g₁ ≤ G' g := hg1LeG.trans (show G^[1] g ≤ G' g from hEnergy.le (by norm_num) le_rfl)
  have hPowLe : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono hg1LeG))).trans (show G^[4] g ≤ G' g from hEnergy.le (by norm_num) le_rfl)
  have hpz : AlgOfSize2 g₁ z (aeval z p) := alg_of_size_mono2 (by omega) (alg_of_size_aeval_of_bounded4 z hpb)
  have hzDist : AlgOfSize2 g₁ z (aeval z (pderiv i p)) := alg_of_size_mono2 (by omega) (alg_of_size_aeval_of_bounded4 z (hpd hpb i))
  have hCoord : ∀ l, AlgOfSize2 g₁ z (z l) := fun l => alg_of_size_mono2 (by omega) (alg_of_size_two_coord2 z l)
  have hzPrimeAlg : ∀ l, AlgOfSize2 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using hCoord l
  have hzMem7 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aeval_mem_of_contains_coords3 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨hSpanEq, hTailBound⟩ := hDescent2 g₁ K n z z' (TrailingCoeffCriterion.generatedBasis_mono (by omega) hSpan) hzPrime3 hzPrimeAlg
  have hRestrict11 : ∀ x ∈ O, AlgOfSize2 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : AlgOfSize2 (G (G (G g₁))) z x := (hTailBound (G (G g₁)) (hG.le_growth_iterate 2 g₁) x).2 hxs
    have hEntryBound : ∀ l, Function.update z' j x l ∈ O ∧ AlgOfSize2 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, alg_of_size_mono2 hPowLe hxz⟩
      · simpa [Function.update_apply, hl] using ⟨hzMem7 l, alg_of_size_mono2 hgOneLeGPrime (hzPrimeAlg l)⟩
    have hmem : jacobianDet4 D (Function.update z' j x) ∈ O := derivative_det_mem D fun l k =>
        hStarEq _ (hEntryBound l).1 (hEntryBound l).2 k
    have hinv : (jacobianDet4 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hJacUnit, inv_one])
    have h3 : D' j x = jacobianDet4 D (Function.update z' j x) * (jacobianDet4 D z')⁻¹ := by
      rw [← (hRefinement K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ hInputNeZero]
    rw [h3]
    exact mul_mem hmem hinv
  have hzPrimeValLt : O.valuation (z' i) < 1 := by simpa [hz'] using hvAux6
  obtain ⟨O', hDivEq2, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i hSpanEq hD' ⟨hz.1, hzMem7⟩ hzPrimeValLt hRestrict11
  have hto : ∀ x, AlgOfSize2 g₁ z x → AlgOfSize2 (G g₁) z' x := fun x hx => (hTailBound g₁ le_rfl x).1 hx
  refine ⟨O', hDivEq2, fun j x hx => ?_, fun x hx => hdom x (hto x (alg_of_size_mono2 (by omega) hx))⟩
  have hZMem6 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (hCoord l))).1 (hz.2 l)
  have hEntryBound : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using hZMem6 l
  have hmem : jacobianDet4 D' (Function.update z j x) ∈ O' := derivative_det_mem D' fun l k => hstab k _ (hEntryBound l)
  have hJacMem : jacobianDet4 D z' ∈ O' := by rw [hJac]; exact (hdom _ (hto _ hzDist)).1 (aeval_mem_of_contains_coords3 hz _)
  rw [← (hRefinement K n D z).1 hD j x, hchain]
  exact mul_mem hmem hJacMem

end ArithmeticCore.EffectiveTranscendence
