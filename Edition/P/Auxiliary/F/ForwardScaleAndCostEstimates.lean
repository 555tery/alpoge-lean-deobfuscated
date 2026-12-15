/- Reading edition
Derives sufficient conditions for an admissible scale, proves monotonicity and cardinality
transfer results, and bounds the arithmetic costs of a forward step.
-/

module

public import P.Auxiliary.T.TwoStageAuxiliaryTransfer
public import P.Auxiliary.T.ThreeLevelPairConsistencyForwardStep

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma le_twice_mul_div {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 := Nat.mul_le_mul_left b (Nat.div_pos h hb)
  rw [mul_assoc]; rw [mul_add] at h1; omega

lemma admissible_scale_of_constant_bounds {K x C C₀ C₀' β w h sizeBound2 : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ sizeBound2)
    (h1 : 256 * C * h ≤ C₀ * (sizeBound2 * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (fourVertexBudget K (x + 1) C₀ C₀' β w).AdmissibleScale h (C * sizeBound2) (sizeBound2 / (8 * (x + 2))) := by
  have c1 : 1 ≤ C ^ 2 := Nat.one_le_pow _ _ (by omega)
  have c2 : 32 ≤ C₀' := le_trans (show C₀ ≥ 32 by omega) (((Nat.le_add_right _ β).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans h3)
  have hσ := le_twice_mul_div (by omega) (hC.trans hN)
  have he := le_twice_mul_div (a := C₀ * w) (b := 32) (by omega) (by nlinarith)
  have hζ := le_twice_mul_div (a := C₀' * w) (b := 32) (by omega) (by nlinarith)
  simp only [GadgetParams.AdmissibleScale, fourVertexBudget]
  generalize sizeBound2 / (8 * (x + 2)) = σ, C₀ * w / 32 = e, C₀' * w / 32 = ζ at *
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2048 * (x + 2) by omega)
    have a1 := Nat.mul_le_mul he hσ
    have a2 := Nat.mul_le_mul_right h hC
    have a3 := Nat.mul_le_mul_right (C * sizeBound2) hC
    have hMulBigNBound := Nat.mul_le_mul (Nat.mul_le_mul_right sizeBound2 h2) hw
    linarith
  · have a1 : C ^ 2 * ((C₀ + β) * (sizeBound2 * w)) ≤ 4 * (ζ * σ) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 * (x + 2) by omega)
      have hZetaMulSigmaLe := Nat.mul_le_mul hζ hσ
      have hMulWBigNLe := Nat.mul_le_mul_right (w * sizeBound2) h3
      linarith
    have a2 : 4 * h ≤ (C₀ + β) * (sizeBound2 * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have a3 := Nat.mul_le_mul_right ((C₀ + β) * (sizeBound2 * w)) (show 1 + 4 * (x + 1) * C ≤ C ^ 2 by nlinarith)
    linarith

lemma local_factor_size_mono [Val] {D i x w s s' : ℕ} {p : GadgetParams} (h : HasTaggedGadget D i p x w s) (e :
    s ≤ s') : HasTaggedGadget D i p x w s' :=
  let ⟨A, a, b, c⟩ := h
  ⟨A, fun t => of_size_le (a t) e,
    fun t y => ⟨(b t y).1, (b t y).2.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ e))⟩, c⟩

lemma pair_box_of_value_card_le [Val] {T : ℕ} {Q J CodeBit Kv LargerIndex : Type} [Fintype Q] [Fintype J]
    [Fintype CodeBit] [Fintype Kv] [Fintype LargerIndex]
    {Frame2 : Frame} {h i : ℕ} {p : BoxBudget} (hWitness : card Kv ≤ card LargerIndex)
    (H : Box Frame2 h i p (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := LargerIndex))) :
    Box Frame2 h i p (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hWitness
  refine (Box.use (ExactReduction.comp (fun y r => r.2.2.elim (fun c => y (r.1, r.2.1, .inl c)) fun l =>
    (Function.partialInv e l).elim 0 fun k => y (r.1, r.2.1, .inr k)) ?_) H).congr fun y => ?_
  · rintro ⟨q, j, c | l⟩
    · exact .coord3 _
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [(DependsOnOneCoord.coord3 (q, j, .inl (.inl true))).map fun _ => 0, .coord3 _]
  · refine prod_congr rfl fun g _ => prod_congr rfl fun q _ => bool_indicator_congr (and_congr_right' ?_)
    refine forall₃_congr fun a b _ => ⟨fun H l => ?_, fun H k => ?_⟩
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [rfl, H _]
    · simpa only [Sum.elim_inr, Function.partialInv_left e.injective, Option.elim_some] using H (e k)

lemma exists_scale_and_exponent (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨t₀, H⟩ := @exists_pow_le_two_pow Val.empty2 (8 * (64 * l ^ 2 + 1)) (5 * e)
  have h := H (t₀ + 1) (by omega)
  generalize ht : t₀ + 1 = t at h
  refine ⟨2 ^ t, 2 * t + 5, ?_, le_trans ?_ h⟩
  · have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_add, pow_mul']
    nlinarith
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    generalize 64 * l ^ 2 = B
    calc B * (2 * t + 5 + 1) ^ 5 ≤ (B + 1) ^ 5 * (8 * t) ^ 5 :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by linarith) _

lemma succ_sq_le_twice_width_mul {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have h1 : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  rw [pow_succ] at h2
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma forward_step_size_bounds {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  have u1 : W * N * w ≤ W * N * s := Nat.mul_le_mul_left _ hs
  have hWNLeWNs : W * N ≤ W * N * s := Nat.le_mul_of_pos_right _ (by omega)
  have hProductLeU := (Nat.mul_le_mul_right (W * N * s) hC).trans_eq hU
  have u4 := Nat.mul_le_mul_left E u1
  have hEMulLe := Nat.mul_le_mul_left E hWNLeWNs
  have hBMulLe := Nat.mul_le_mul_left B u1
  have hERMulLe := Nat.mul_le_mul_left (E * R) hWNLeWNs
  constructor <;> linarith [(W * N * s).zero_le, (E * (W * N * s)).zero_le, (B * (W * N * s)).zero_le]

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
