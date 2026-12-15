/- Reading edition
Combines weight estimates, coordinate reindexing and bounded local products to obtain a
three-level forward step for a box representing pair consistency.
-/

module

public import P.Auxiliary.T.TwoStageAuxiliaryTransfer
public import P.Auxiliary.L.LocalCircuitsWithAdvice
public import P.Auxiliary.P.ProductWeightCutsAndKernelRestriction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma weight_prod_eq_sum_weights {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma box_mono_of_depth_eq [Val] {T : ℕ} {ι : Type} [Fintype ι] {Frame2 : Frame} {h i : ℕ} {p q : BoxBudget}
    {f : (BinaryVector T → ι → F) → LaurentPoly}
    (H : Box Frame2 h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box Frame2 h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma sum_bound_of_activity_and_flags {PortIndex : Type} [Fintype PortIndex] {b : PortIndex → ℝ} {act fl : PortIndex →
    ℕ} {S : ℝ} {N w x σ sizeBound2 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * sizeBound2 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ sizeBound2) (hCardMulNLe : card PortIndex * N ≤ sizeBound2)
        (hΔ : Δ ≤ sizeBound2 * w)
    (hν : ν ≤ sizeBound2 * w) : ∑ t, b t ≤ 2 * (card PortIndex * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ sizeBound2 * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w hCardMulNLe
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def reassocAssignment (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def copyInputIndex (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma copy_input_eq_interval_model (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (copyInputIndex e q v)) = reassocAssignment (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma sum_reindex_curried_copies {A : Type} [Fintype Q] [Fintype A] (f : (BinaryVector T × Q → A → F) → LaurentPoly) :
    ∑ u : BinaryVector T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def Control {PortIndex A TriBits : Type} [Fintype PortIndex] [Fintype TriBits] (fl : Bool × Bool → TriBits →
    A) (σ : ℕ) (y : PortIndex → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma bounded_flag_product_size_with_advice [Val] [Fintype Q] {TriBits : Type} [Fintype TriBits] {s :
    ℕ} {paddedTensor : ((X ⊕ A₁) ⊕ A₂ → F) → LaurentPoly} (h : hasSizeBound s paddedTensor)
    (e : Q → X → Y) (fl : Bool × Bool → TriBits → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × TriBits) ≤ 2 ^ T) :
    hasSizeWithAdvice (4 * (10 ^ 5 * (card (Q × TriBits) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : BinaryVector T → Y ⊕ Q × (A₁ ⊕ A₂) → F => indicator2 (Control fl σ fun (t : BinaryVector T × Q) j =>
          x t.1 (.inr (t.2, j))) *
        ∏ t : BinaryVector T × Q, paddedTensor fun v => x t.1 (copyInputIndex e t.2 v) := by
  refine ((hasFamilySizeWithAdvice.abelianProd fun c : Bool × Bool => hasFamilySizeWithAdvice.of_dist_le2
      (weight_sum_le_local (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × TriBits) => x (.inr (p.1, fl c p.2))) (fun _ => .coord3 _) σ hT)).mul
    (hasFamilySizeWithAdvice.compare_of_coordinate_dependence (prod_uniform fun q =>
        reindex_vars h (copyInputIndex e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_boolIndicator, Control, weight_prod_eq_sum_weights, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma pair_indicator_mul_eq_prod_copies [Fintype Q] {J CodeBit Kv S : Type} (z : BinaryVector T →
    Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) (a b : BinaryVector T → Q × S → F) :
    flaggedConsistencyProduct z * indicator2 (a = b) = ∏ t, pairConsistencyIndicator (fun j => copyInput (join2 z a b) t (.inl j)) *
      indicator2 (∀ j, copyInput (join2 z a b) t (.inr (false, j)) = copyInput (join2 z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_boolIndicator, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (bool_indicator_congr ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem pair_consistency_forward_step [Val] {Frame2 : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : GadgetParams} {p' : BoxBudget}
    (HI : HasTwoStageTransfer Frame2.D i p x w s C) (hF : Frame2.Flat i (i + 3) h) (Q J CodeBit : Type)
        [Fintype Q] [Fintype J] [Fintype CodeBit]
    (hQ : card Q ≤ W) (hIndexJ : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card CodeBit ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.AdmissibleScale h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : Frame2.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrictSelectorSlots : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ Good : (BinaryVector T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Good S) ∧
        Box Frame2 h (i + 3) p' fun y : BinaryVector T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          indicator2 (Good fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * flaggedConsistencyProduct y) :
    Box Frame2 h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (flaggedConsistencyProduct (T := T) (Q := Q) (J :=
          J) (CodeBit := CodeBit) (Kv := BlockCoordinate x w)) := by
  obtain ⟨A₁, A₂, J', TriBits, hPlaneNorm, _, _, _, _, _, F₁, paddedTensor, r, f₁, f₂, nm, hCardBound, hSizeBound,
      cF, cN, hL, hLogN, hr, E₁, E₂, hnm, hEstimate⟩ :=
    HI J CodeBit N k τ hIndexJ hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨Good, hG, hB⟩ := restrictSelectorSlots J' hSizeBound
  choose b hb frame_nonzero using hEstimate
  have hCNLe : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have hCardLe : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using hCardBound.trans (Nat.mul_le_mul_right _ hCNLe)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ hCNLe
  have hCardLeftProd : card (BinaryVector T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have hCardRightProd : card (Q × TriBits) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans hCNLe)
  have hPaddedBound : ∀ z, VarsInRange 0 (i + 2) (paddedTensor z * pairConsistencyIndicator (r z)) ∧
      norm2 Frame2.D (paddedTensor z * pairConsistencyIndicator (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((hLogN z).1.mono (by omega) le_rfl).mul (IsSign.indicator2 _).f670928, norm_mul_le2.trans ((mul_le_of_le_one_right
      (normOf_nonneg _ _) (norm_indicator_le_one _)).trans ((hLogN z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → TriBits → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine box_mono_of_depth_eq (Box.of_auxiliary_sum (m := m) (e := 3) _ (fun y p => r (fun v =>
      y (copyInputIndex copyIndex p.1 v)) p.2) (fun p => (hr p.2).reindex2 _)
    (bounded_flag_product_size_with_advice hL copyIndex fl σ (hCardRightProd.trans hT)) (fun y =>
        ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _)).trans ?_)
    refine (norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => normOf_nonneg _ _) fun _ _ => (hLogN _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs hCardLeftProd).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun _ _ => (hLogN _).1.mono (by omega) (by omega))
  · have hc' : c + card (BinaryVector T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + Frame2.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hCardLeftProd).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := kernel_approx_two_stage_product (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono hCNLe cs) (hF.sub2 le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_function_eq_pow, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) hCardLe)) hc'
      (admissible_scale_of_u_le hp (Nat.mul_le_mul_right _ hCardLeftProd)) fun z => copyInput (join2 z.1 z.2.1 z.2.2)
    have R₂ := kernel_approx_restrict_product_sum (T := T) (Q := Q) (c := c) (i := i + 2) (hF.sub2 (by omega) (by omega) le_rfl)
      (fun z a => paddedTensor (reassocAssignment z a) * pairConsistencyIndicator (r (reassocAssignment z a))) (fun z a =>
          nm (reassocAssignment z a)) b (fun _ _ => hPaddedBound _)
      (m' := E * N * w) (by rw [card_function_eq_pow, ZMod.card]; exact Nat.pow_le_pow_right two_pos hCardLe)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_sum_elim _) (fun _ y => Control fl σ y)
      (fun z y => Good fun t => r (reassocAssignment (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y zAlt yAlt nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => pair_indicator_mul_eq_prod_copies ..)
        fun z a a' => ?_
      · rw [sum_assignments_sum_type]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (bool_indicator_congr ?_) rfl
        rw [Control, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum_reindex_curried_copies]
        refine sum_congr rfl fun u _ => ?_
        simp only [flaggedConsistencyProduct, copy_input_eq_interval_model, prod_mul_distrib, ← indicator_mul, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (sum_bound_of_activity_and_flags (Δ := Frame2.Δ) (ν := card (BinaryVector T × Q) * card hPlaneNorm) (fun t =>
        frame_nonzero _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ hCardLeftProd) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) yAlt)
        rw [weight_prod_eq_sum_weights, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [weight_prod_eq_sum_weights, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => zAlt c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul hCardLeftProd (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_function_eq_pow, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ hCardLe) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ hCardLe)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) hIndexJ)) _

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
