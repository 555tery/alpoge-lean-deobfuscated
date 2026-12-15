/- Reading edition
Combines weight bounds for local fibers into a bound for constrained products and applies
it to restrict kernel sums over copied inputs.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.T.TwoStageBoundedProductExpansion

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma cut_out_in_weight_constrained_prod {PortIndex Λ A IsPlaneNorm : Type} [Fintype PortIndex] [Fintype A]
    [Fintype IsPlaneNorm] {sd : Λ → Bool} (G : (Λ → F) → A → LaurentPoly)
    (nm : (Λ → F) → A → IsPlaneNorm → F) (b : (IsPlaneNorm → F) → ℝ)
    (hb : ∀ ν, CutOutInWeight2 sd (b ν) fun z => ∑ a, indicator2 (nm z a = ν) * G z a) (P : (PortIndex → Λ → F) → (PortIndex → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    CutOutInWeight2 (fun p : PortIndex × Λ => sd p.2) (B + (card PortIndex * card IsPlaneNorm : ℕ)) fun z =>
      ∑ a : PortIndex → A, indicator2 (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let isGood : (PortIndex → IsPlaneNorm → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, CutOutInWeight2 (fun p : PortIndex × Λ => sd p.2) B fun z => indicator2 (isGood ν) *
      ∏ t, ∑ a, indicator2 (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : isGood ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((CutOutInWeight2.abelianProd fun t => (hb (ν t)).reindex2 (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [bool_indicator_of_true hν, one_mul]
      simpa only [e] using hB z a p g
    · exact CutOutInWeight2.topPath.congr fun _ => by rw [bool_indicator_of_false hν, zero_mul]
  refine (CutOutInWeight2.pairing_radical_bound (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_pi, mul_sum, prod_mul_distrib, prod_boolIndicator, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (indicator2 (isGood _)), sum_indicator_eq_mul]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (bool_indicator_congr ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def copyIndex (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def copyInput (x : BinaryVector T → Q × Λ ⊕ Bool × Q × S → F) (t : BinaryVector T × Q) : Λ ⊕ Bool × S → F :=
    fun v => x t.1 (copyIndex t.2 v)

lemma copy_cut_bound_of_weight_gap [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((BinaryVector T × Q) × (Λ ⊕ Bool × S) →
    F) → LaurentPoly} (c : Bool)
    (H : CutOutInWeight2 (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    HasRankAtMost (card (BinaryVector T → Q × S → F) / 2 ^ Δ) (fun (q : (BinaryVector T → Q × Λ → F) × (BinaryVector T → Q × S → F)) b =>
      Φ fun p => copyInput (join2 q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((HasRankAtMost.comp H (fun q p => copyInput (join2 q.1 q.2 q.2) p.1 p.2) fun b p => copyInput (join2 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_function_eq_pow, card_function_eq_pow]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma kernel_approx_restrict_product_sum [Fintype Q] [Fintype Λ] [Fintype S] {A IsPlaneNorm : Type} [Fintype A]
    [Fintype IsPlaneNorm] {Frame2 : Frame}
    {h i c m m' : ℕ} (hF : Frame2.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → LaurentPoly)
    (nm : (Λ ⊕ Bool × S → F) → A → IsPlaneNorm → F) (b : (IsPlaneNorm → F) → Bool → ℝ)
    (hG : ∀ z a, VarsInRange 0 i (G z a) ∧ norm2 Frame2.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (BinaryVector T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, indicator2 (nm z a = ν) * G z a)
    (Control TaggedIndex : (BinaryVector T × Q → Λ ⊕ Bool × S → F) → (BinaryVector T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (Control z a → Control z' a') ∧ (TaggedIndex z' a' → TaggedIndex z a))
    (hB : ∀ z a, Control z a → ¬ TaggedIndex z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - Frame2.Δ - (card (BinaryVector T × Q) * card IsPlaneNorm : ℕ))) :
    kernelApprox Frame2 h i 1 c
      (fun z a a' => ∑ y, indicator2 (Control (copyInput (join2 z a a')) y) * ∏ t, G (copyInput (join2 z a a') t) (y t))
      fun z a a' => ∑ y, indicator2 (Control (copyInput (join2 z a a')) y ∧ TaggedIndex (copyInput (join2 z a a')) y) *
        ∏ t, G (copyInput (join2 z a a') t) (y t) := by
  let sd : (BinaryVector T × Q → Λ ⊕ Bool × S → F) → (BinaryVector T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => Control z a ∧ ¬ TaggedIndex z a ∧ sd z a = c
  have cut := fun c => copy_cut_bound_of_weight_gap (Δ := Frame2.Δ) c (cut_out_in_weight_constrained_prod G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - Frame2.Δ - (card (BinaryVector T × Q) * card IsPlaneNorm : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have f670928 : ∀ (R : (BinaryVector T × Q → A) → Prop) (z : BinaryVector T × Q → _), VarsInRange 0 i (∑ y,
      indicator2 (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => VarsInRange.sum2 fun _ _ => (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun _ _ => (hG _ _).1)
  have hEval : ∀ (R : (BinaryVector T × Q → A) → Prop) (z : BinaryVector T × Q → _),
      norm2 Frame2.D (∑ y, indicator2 (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (BinaryVector T × Q) * (m' + m)) := fun R z => by
    refine (norm_sum_le2 _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (BinaryVector T × Q)) fun y _ => ?_).trans ?_)
    · refine norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _)).trans ?_)
      refine (norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => normOf_nonneg _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_function_eq_pow, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine kernelApprox.drop (dropPoly := fun z a a' => ∑ y, indicator2 (P false (copyInput (join2 z a a')) y) * ∏ t,
      G (copyInput (join2 z a a') t) (y t))
    (right2 := fun z a a' => ∑ y, indicator2 (P true (copyInput (join2 z a a')) y) * ∏ t, G (copyInput (join2 z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨f670928 _ _, f670928 _ _, f670928 _ _⟩) (fun _ _ _ => ⟨hEval _ _, hEval _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize copyInput (join2 z a a') = x
  by_cases h1 : Control x y <;> by_cases h2 : TaggedIndex x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
