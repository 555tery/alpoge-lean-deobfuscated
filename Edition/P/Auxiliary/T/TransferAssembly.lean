/- Reading edition
Assembles reflexivity, composition, replication, square and group-product transfers into
iterated contracting transfers whose potential factor shrinks geometrically, with size
bounds of the form (40960·|D|)^(5^j).
-/

module

public import P.Auxiliary.S.StarSquareStep
public import P.Auxiliary.G.GroupProductStep
import P.Auxiliary.R.ReplicationTransfer
import P.Auxiliary.S.SquareStepTransfer
import P.Auxiliary.P.ProductTransferStep
import P.Auxiliary.I.IteratedExpansionContractionBounds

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

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

lemma SingleStepContraction.refl2 : SingleStepContraction hyp D D 0 1 1 := transfer_iff_forall_step.2 fun c =>
    ⟨c + 1, 0, transferStep.refl2 c⟩

lemma SingleStepContraction.trans {e e' l l' w w'} (h : SingleStepContraction hyp D D' e l w) (h' :
    SingleStepContraction hyp D' D'' e' l' w') (hPos19 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : SingleStepContraction hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine transfer_iff_forall_step.2 fun c => ?_
  obtain ⟨a, f, first⟩ := transfer_iff_forall_step.1 h c
  obtain ⟨b, g, second⟩ := transfer_iff_forall_step.1 h' a
  obtain ⟨m, t, hc⟩ := exists_compositionConstants hPos19 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc hPos19 hw0.le hw⟩

theorem transfer_sigma_replicate (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : SingleStepContraction hyp D (Σ _ : D, Fin r) 0 2 1 :=
  transfer_iff_forall_step.2 fun c => (exists_replicate_transfer D hr c).imp fun t h => ⟨0, h⟩

theorem exists_contracting_transfer (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasEqualityFactorization 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    SingleStepContraction hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := exists_square_transfer_fin hh D hD
  exact ⟨replicatedSquareIndex D (Fin σ), inferInstance, pos, size, transfer_iff_forall_step.2 move⟩

theorem transfer_product_group (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BinaryVector k) {f₁ : G₁ → Equiv.Perm (BinaryVector k)}
    {fl : G → Equiv.Perm (BinaryVector k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasTranslationFactorizations 𝓕 p j fl β ld)
    (hR : HasBoundedTranslationRouting f₁ (card G) β (ld + 1) lam) : SingleStepContraction hyp D (productIndex G₁ G) 1
        (192 * lam + 24) 1 :=
  transfer_iff_forall_step.2 (exists_product_transfer D hk port hh hR)

lemma exists_iterated_contraction {e l w} (h : SingleStepContraction hyp D D e l w) (hl : l ≤ 1 / 8) (hw :
    w ≤ 1 / 2) : ∃ c f, IteratedContraction hyp D c f e := by
  obtain ⟨c, f, move⟩ := transfer_iff_forall_step.1 h 0
  obtain ⟨C, hC⟩ := move.exists_iterated_contraction hl hw
  exact ⟨C, f, hC⟩

private lemma exists_contracting_transfer_iter (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasEqualityFactorization 𝓕 p j) (D :
    Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      SingleStepContraction hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using SingleStepContraction.refl2⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', hTransfer, hContraction⟩ := exists_contracting_transfer hh D' pos
    refine ⟨D'', inferInstance, pos', hTransfer.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans hContraction (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma two_mul_le_two_pow_of_pow_bound {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have routing_exists : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact two_pow_mono exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul routing_exists hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma exists_replication_embedding {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ BinaryVector k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have hCardSigma : card (Σ _ : D, Fin r) = card D * r := by simp
  have hCardEqPow : card (BinaryVector k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [hCardSigma]
    nlinarith
  · rw [Fintype.card_prod, hCardSigma, hCardEqPow, Fintype.card_bool]
    linarith

theorem iterate2 (hC : ApproxClosureExistence) : PermutationContractionExistence := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have hHalfPowLe : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG hFlag hβ hLocalData => ?_⟩
  obtain ⟨f₁, routing_exists⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hLocalData
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have hCardEq : card (productIndex (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_productIndex, Fintype.card_fin]
    ring
  have hPowCardPos : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := exists_contracting_transfer_iter (hyp := fun 𝓕 p j =>
      HasEqualityFactorization 𝓕 p j ∧ HasTranslationFactorizations 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (productIndex (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := exists_replication_embedding pos (two_mul_le_two_pow_of_pow_bound
      (by norm_num) hk hFlag (hCardEq ▸ size))
  have round := (stars.trans (transfer_sigma_replicate D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (transfer_product_group _ fill port (fun _ _ _ => And.right) routing_exists) (by positivity) (by positivity)
        (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := exists_iterated_contraction round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
