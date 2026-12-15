/- Reading edition
Defines when square and shift gadgets exist with bounded size and degree, derives square
gadgets from row hypotheses, and asserts shift encodings exist for suitable group
generators given a hypothesis.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFramework
public import P.Auxiliary.U.UniformWitnessesAboveCubicThreshold
import P.Auxiliary.S.SquareGadgetConstruction
import P.Auxiliary.C.CayleyTensorRealizationAssembly

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def hasSquareGadget [Val] (D j : ℕ) (p : GadgetParams) (l s : ℕ) : Prop := ∃ A : SideFactorFamily (LatticeExpression l),
    IsEqualityFactorization D j p A ∧
  ∀ row st side, hasCubeInputSize s (A row st side) ∧ ∀ a, VarsInRange j (j + 1) (A row st side a) ∧
      norm2 D (A row st side a) ≤ 2 ^ (2 * s)
def hasShiftGadget [Val] (D j : ℕ) (p : GadgetParams) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : TranslationFactorFamily (LatticeExpression l) H G β ld,
        IsPermutationFactorization D j p fl (· + q) A ∧
  ∀ st v, hasCubeInputSize s (A st v) ∧ ∀ a, VarsInRange j (j + 1) (A st v a) ∧ norm2 D (A st v a) ≤ 2 ^ (2 * s)

theorem hasSquareGadget_of_rows [Val] {D j l s : ℕ} {p : GadgetParams} (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    hasSquareGadget D j p l (1000 * (s + 2 ^ l)) := exists_row_gadget h

def shiftEncoding {k d : ℕ} (g : Fin d → BinaryVector k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.Has2 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → hasShiftGadget D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * size2 (2 ^ l)⟩ l
      (K * 2 ^ l * size2 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem exists_shift_encoding (h : PermutationApproximationHypothesis) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀,
    ∃ (d : ℕ) (g : Fin d → BinaryVector k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, shiftEncoding g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, hGAux, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := GroupTensor.exists_threshold_exp_bound b
  have hK : 0 < GroupTensor.totalWidth (2 ^ k) d β ld := by unfold GroupTensor.totalWidth; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * GroupTensor.totalWidth (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * GroupTensor.totalWidth (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := GroupTensor.cayley_graph_tensor_realization hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma hasSquareGadget.mono [Val] {D j l s s' : ℕ} {p p' : GadgetParams} (h : hasSquareGadget D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : hasSquareGadget D j p' l s' := by
  obtain ⟨A, ⟨ψ, degree_blockSum_ge, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (degree_blockSum_ge x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨of_size_le (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma hasShiftGadget.mono [Val] {D j l s s' β ld : ℕ} {p p' : GadgetParams} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : hasShiftGadget D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : hasShiftGadget D j p' l s' fl β ld := fun q => by
  obtain ⟨A, degree_blockSum_ge, hA⟩ := h q
  exact ⟨A, fun x => (degree_blockSum_ge x).mono h1 h2 h3 h4, fun st v => ⟨of_size_le (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
