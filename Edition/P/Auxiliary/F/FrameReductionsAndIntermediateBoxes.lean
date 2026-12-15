/- Reading edition
Defines weighted reductions relative to a frame, proves composition and monotonicity, and
combines a reduction with later box bounds to obtain a bounded intermediate function.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.W.WeightedPushforwardsAndRankBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def FrameReduction [Val] (Frame2 : Frame) (i c : ℕ) (p : BoxBudget) [Fintype ι] (f : (BinaryVector T → ι → F) → LaurentPoly)
    (g : (BinaryVector T → κ → F) → LaurentPoly) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryVector T → ι ⊕ A → F) → LaurentPoly) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    hasSizeWithAdvice p.s p.α L ∧ (∀ x, norm2 Frame2.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VarsInRange 0 (i + p.f670928) (L x)) ∧
        (∀ k, DependsOnOneCoord (r · k)) ∧
    ∀ h, kernelApprox Frame2 h i p.f670928 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : BinaryVector T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma depends_on_one_coord_comp {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : DependsOnOneCoord φ) (hr : ∀ k,
    DependsOnOneCoord (r · k)) :
    DependsOnOneCoord fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma aux_assignment_card_le {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (BinaryVector T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (BinaryVector T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_aux_norm_le {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BinaryVector T → A → F) → LaurentPoly}
    (hw : ∀ u, norm2 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm2 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_norm_le_of_card_bound (aux_assignment_card_le h) hw

private lemma two_pow_mul_two_pow_mono {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma kernelApprox.weighted_sum_reindex {Frame2 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → LaurentPoly} (H : kernelApprox Frame2 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ =>
        Φ' z) (M : Z' → A → LaurentPoly)
    (r : Z' → A → Z) (he : ∀ z y, VarsInRange 0 i (M z y)) (hn : ∀ z, ∑ y, norm2 Frame2.D (M z y) ≤ 2 ^ m) :
    kernelApprox Frame2 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.weighted_sum2 (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).reindex_endpoints
    (Equiv.punitProd Unit).symm

private lemma Box.mono_of_same_span [Val] [Fintype ι] {Frame2 : Frame} {h i : ℕ} {p q : BoxBudget} {f : (BinaryVector T →
    ι → F) → LaurentPoly}
    (H : Box Frame2 h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box Frame2 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, hExpEqPow2, hPenaltyBound⟩ := e
  refine ⟨S, _, B, hS.trans hPenaltyBound, hB.mono e2 hExpEqPow2 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (two_pow_mul_two_pow_mono e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {Frame2 : Frame} {i c c' s α a : ℕ} {p q : BoxBudget}
  {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) → LaurentPoly} {k : (BinaryVector T → κ' → F) → LaurentPoly}
lemma FrameReduction.mono (H : FrameReduction Frame2 i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h :
    p.Le q) : FrameReduction Frame2 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, hExpEqPow2, hPenaltyBound⟩ := h
  exact ⟨A, _, L, r, hA.trans hPenaltyBound, hL.mono e2 hExpEqPow2 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (two_pow_mul_two_pow_mono e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma FrameReduction.of_dist_le2 (H : ExactReduction s α a f g) : FrameReduction Frame2 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, hasFamilySizeWithAdvice.lift' (V := Val.empty2) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).norm_from_zero_le, (hs x).f670928⟩, hr,
    fun h => (kernelApprox.refl2 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma FrameReduction.trans (H : FrameReduction Frame2 i c p f g) (H' : FrameReduction Frame2 (i + p.f670928)
    (c + (p.S + p.cm) * 2 ^ T) q g k) :
    FrameReduction Frame2 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have hFstElim z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have hSndElim z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, hFstElim, Sum.elim_inr]
  have hSndOneCoord : ∀ j, DependsOnOneCoord (snd · j) := by
    rintro (j | j)
    exacts [(hr j).reindex2 _, .coord3 _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.reindex2 _).mul (hL'.comp snd hSndOneCoord), fun x => ⟨?_, ?_⟩, fun j =>
        depends_on_one_coord_comp (hr' j) hSndOneCoord, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (norm_mul_le_pow_add (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show VarsInRange 0 (i + (p.f670928 + q.f670928)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).weighted_sum_reindex
      (fun (z : BinaryVector T → ι → F) (u : BinaryVector T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_aux_norm_le hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [sum_assignments_sum_type, hFstElim, hSndElim, mul_sum, mul_assoc]

lemma FrameReduction.both (H : FrameReduction Frame2 i c p f g) (hk : ∀ x, IsSign (k x)) :
    FrameReduction Frame2 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have hOwnElim z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.reindex2 _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.coord3 _, (hr j).reindex2 _]
  · have hZeroCase := kernelApprox.weighted_sum_reindex (c := c) (m := 0) (hR h)
      (fun (z : BinaryVector T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).f670928) fun z => by simpa using (hk _).norm_from_zero_le
    refine hZeroCase.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [SignedSumProduct.both, Fintype.sum_unique]
    · simp only [SignedSumProduct.both, Fintype.sum_unique, hOwnElim, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma reduce_to_global_consistency (𝓛 : LayeredLayout) (Φ : (BinaryVector 𝓛.T → 𝓛.BlockIndex × 𝓛.GateInput → F) → LaurentPoly) :
    ExactReduction (card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.BlockIndex * card 𝓛.BoxRow *
        2 ^ (𝓛.l + 1)) (𝓛.leadingCoefficientSpace Φ)
      (both (globalFlaggedConsistency (J := 𝓛.PortIndex) (CodeBit := 𝓛.CodeBit) (Kv := BinaryVector (𝓛.l + 1))) Φ) := by
  let A := (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1)
  have hA : card A = card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, indicator2 (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.portValue (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => IsSign.abelianProd fun g => IsSign.indicator2 _, ?_, fun x => ?_⟩
  · let _ := Val.empty2
    have v (j : 𝓛.LayerInputIndex ⊕ A) : DependsOnOneCoord fun x : 𝓛.LayerInputIndex ⊕ A → F => x j := .coord3 j
    exact hasFamilySizeWithAdvice.compare_of_coordinate_dependence (of_size_le (indicator_forall fun a : A =>
        atom_relation (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .coord3 _
  · simp only [LayeredLayout.leadingCoefficientSpace, both, globalFlaggedConsistency, prod_boolIndicator, A,
      Prod.forall, Sum.elim_inl, Sum.elim_inr]

def IntermediateBoxBound [Val] (Frame2 : Frame) (𝓛 : LayeredLayout) (E : (𝓛.GateInput → F) →
    LaurentPoly) (h i₁ k₁ c m i₂ r : ℕ) (p : BoxBudget) : Prop :=
  ∃ mid : (BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) → LaurentPoly,
    kernelApprox Frame2 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.leadingCoefficientSpace (prodGates E) z) (fun z _ _ => mid z) ∧
    (∀ x, norm2 Frame2.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ VarsInRange 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box Frame2 h i p mid

theorem intermediate_box_of_reduction [Val] {Frame2 : Frame} {𝓛 : LayeredLayout} {E : (𝓛.GateInput → F) →
    LaurentPoly} [Fintype κ] {g : (BinaryVector 𝓛.T → κ → F) → LaurentPoly}
    {h i₁ c i₂ r : ℕ} {p q : BoxBudget} (H : FrameReduction Frame2 i₁ c p (𝓛.leadingCoefficientSpace (prodGates E)) g)
        (hg : ∀ x, IsSign (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box Frame2 h i q g) :
    IntermediateBoxBound Frame2 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(norm_sum_le2 _ _).trans (sum_aux_norm_le hA fun u => ?_), VarsInRange.sum2 fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact norm_mul_le2.trans ((mul_le_of_le_one_right (normOf_nonneg _ _) (hg _).norm_from_zero_le).trans (hn _).1)
  · exact (hn _).2.mul (hg _).f670928
  let own (x : (𝓛.LayerInputIndex ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.LayerInputIndex ⊕ A) : F := x (j.map .inl id)
  have hOwnJoin z a b u g : own (Sum.elim (join2 (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.of_auxiliary_sum (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).reindex2 _) (hL.reindex2 _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (kernelApprox.refl2 _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).mono_of_same_span (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [hOwnJoin, bool_indicator_of_true (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma product_reduction_zero_cost {Q GateInput : Type} [Fintype Q] {t : ℕ} (E : (GateInput → F) → LaurentPoly) :
    ExactReduction 0 0 0 (prodGates (T := T) (J := Q × BinaryVector t) E)
      (prodGates (J := Q) fun x : BinaryVector t × GateInput → F => ∏ g, E fun k => x (g, k)) := by
  convert ExactReduction.comp (T := T) (g := prodGates (J := Q) fun x : BinaryVector t × GateInput → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × BinaryVector t) × GateInput → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .coord3 _) using 2 with x
  simp only [prodGates, Fintype.prod_prod_type]

end
end AuxiliaryTheory.SignedSumProduct
