/- Reading edition
Defines additive box budgets and exact weighted reductions, then proves rules for
composing reductions, enlarging budgets, and combining boxes on flat frame intervals.
-/

module

public import P.Auxiliary.A.ActivePairConsistencyAndInvolutions
public import P.Auxiliary.B.BatchedBoxRepresentations
public import P.Auxiliary.U.UniformWitnessesAboveCubicThreshold
import P.Auxiliary.C.CoordinateSplittingAndKernelTransfer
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

structure BoxBudget where
  f670928 : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add BoxBudget := ⟨fun p q => ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def BoxBudget.Le (p q : BoxBudget) : Prop := p.f670928 ≤ q.f670928 ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def join2 {S : Type} (z : BinaryVector T → ι → F) (a b : BinaryVector T → S → F) : BinaryVector T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (Frame2 : Frame) (h i : ℕ) (p : BoxBudget) [Fintype ι] (f : (BinaryVector T → ι → F) → LaurentPoly) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (BinaryVector T → ι ⊕ Bool × S → F) → LaurentPoly), card S ≤ p.S ∧ hasSizeWithAdvice p.s p.α B ∧
    (∀ x, norm2 Frame2.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VarsInRange 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Frame2.s ≤ h →
      kernelApprox Frame2 h i p.f670928 c (fun z (a b : BinaryVector T → S → F) => f z * indicator2 (a = b)) fun z a b => B (join2 z a b)

def ExactReduction (s α a : ℕ) (f : (BinaryVector T → ι → F) → LaurentPoly) (g : (BinaryVector T → κ → F) → LaurentPoly) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryVector T → ι ⊕ A → F) → LaurentPoly) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @hasSizeWithAdvice Val.empty2 _ _ s α L ∧ (∀ x, IsSign (L x)) ∧ (∀ k, DependsOnOneCoord (r · k)) ∧
    ∀ x, f x = ∑ u : BinaryVector T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def flaggedConsistencyProduct {Q J CodeBit Kv : Type} [Fintype Q] (x : BinaryVector T → Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) →
    F) : LaurentPoly :=
  ∏ g, ∏ q, pairConsistencyIndicator fun p => x g (q, p)
def deductionProduct {Q J CodeBit Kv : Type} [Fintype Q] (x : BinaryVector T → Q × J × (CodeBit ⊕ Kv) → F) : LaurentPoly :=
  ∏ g, ∏ q, Deduction2 fun p => x g (q, p)
def globalFlaggedConsistency {J CodeBit Kv : Type} (x : BinaryVector T → J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : LaurentPoly :=
  pairConsistencyIndicator (J := BinaryVector T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (BinaryVector T → ι → F) → LaurentPoly) (g : (BinaryVector T → κ → F) → LaurentPoly) (x : BinaryVector T →
    ι ⊕ κ → F) : LaurentPoly :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (Frame2 : Frame) (T h i : ℕ) (p : BoxBudget)
def FlaggedBoxBound (W N τ v : ℕ) : Prop := ∀ (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card CodeBit ≤ τ → card Kv ≤ v → Box Frame2 h i p (flaggedConsistencyProduct (T :=
      T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
def DeductionBoxBound (W N b : ℕ) : Prop := ∀ (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card CodeBit + card Kv ≤ b → Box Frame2 h i p (deductionProduct (T := T) (Q :=
      Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
def GlobalFlaggedBoxBound (N τ v : ℕ) : Prop := ∀ (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv],
  card J ≤ N → card CodeBit ≤ τ → card Kv ≤ v → Box Frame2 h i p (globalFlaggedConsistency (T := T) (J :=
      J) (CodeBit := CodeBit) (Kv := Kv))
end

def FrameSetup (V : Val) (Frame2 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  Frame2.Flat i₀ i₁ h ∧ Frame2.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ,
      UniformFourVertexRepresentation (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.Has2 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ Frame2.D

section
variable {s s' α α' a a' : ℕ} {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) →
    LaurentPoly} {k : (BinaryVector T → κ' → F) → LaurentPoly}
lemma ExactReduction.mono (H : ExactReduction s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : ExactReduction s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @hasFamilySizeWithAdvice.mono Val.empty2 _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma ExactReduction.trans (H : ExactReduction s α a f g) (H' : ExactReduction s' α' a' g k) : ExactReduction (s +
    s') (α + α') (a + a') f k := by
  let := Val.empty2
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, DependsOnOneCoord (φ · j) := by
    rintro (j | j)
    exacts [(hr j).reindex2 ρ, .coord3 _]
  have hComp20 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.reindex2 ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => depends_on_one_coord_comp2 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', sum_assignments_sum_type, mul_sum, mul_assoc, φ, hComp20, Sum.elim_inr]
lemma ExactReduction.comp (r : (ι → F) → κ → F) (hr : ∀ j, DependsOnOneCoord (r · j)) : ExactReduction 0 0 0 (fun x =>
    g fun h => r (x h)) g := by
  let := Val.empty2
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (hasFamilySizeWithAdvice.compare_of_coordinate_dependence representable_one).mono le_rfl le_rfl fun _ _ =>
        prod_const_one, fun _ => .one2, fun j => (hr j).reindex2 _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {Frame2 : Frame} {h i i₁ : ℕ} {p q : BoxBudget}
private lemma Box.mono_of_span_eq (H : Box Frame2 h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box Frame2 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, hAuxBound, hFinalBound⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans hFinalBound, hB.mono e2 hAuxBound fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box Frame2 h i p f) (e : p.Le q) (hF : Frame2.Flat i (i + q.f670928) h) : Box Frame2 h i q f := by
  refine Box.mono_of_span_eq (p := { p with f670928 := q.f670928 }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.trivial_extension (hF.sub2 (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box Frame2 h i p f) (e : ∀ x, f' x = f x) : Box Frame2 h i p f' := by rwa [funext e]
lemma Box.of_dist_le2 (H : @hasSizeWithAdvice Val.empty2 _ _ s α f) (hf : ∀ x, IsSign (f x)) : Box Frame2 h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (hasFamilySizeWithAdvice.of_trivial_valuation H).reindex2 _,
    fun x => ⟨by simpa using (hf _).norm_from_zero_le, (hf _).f670928⟩, fun c _ =>
      (kernelApprox.refl2 _).congr (fun _ _ _ => rfl) fun z a b => by simp [join2, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def leftAuxInclusion : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma join_comp_left_aux_inclusion (z : BinaryVector T → ι → F) (a b : BinaryVector T → S ⊕ S' → F) (g : BinaryVector T) :
    join2 z a b g ∘ leftAuxInclusion = join2 z (splitArrayEquiv _ S S' a).1 (splitArrayEquiv _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma join_right_aux_restriction (w : BinaryVector T → κ → F) (z : BinaryVector T → ι → F) (a b : BinaryVector T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => join2 z a b g (.inr (p.1, .inr p.2))) =
      join2 w (splitArrayEquiv _ S S' a).2 (splitArrayEquiv _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.of_auxiliary_sum {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (BinaryVector T → (ι ⊕ Bool × S) ⊕ A → F) → LaurentPoly)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, DependsOnOneCoord (r · j)) (hL : hasSizeWithAdvice s α L)
    (hn : ∀ x, norm2 Frame2.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ VarsInRange 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + Frame2.s ≤ h → kernelApprox Frame2 h i e c (fun z (a b : BinaryVector T → S →
        F) => f z * indicator2 (a = b))
      fun z a b => ∑ u : BinaryVector T → A → F, L (fun g => Sum.elim (join2 z a b g) (u g)) *
        g fun h => r (Sum.elim (join2 z a b h) (u h))) (H' : Box Frame2 h (i + e) p g) :
    Box Frame2 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, hn2, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map leftAuxInclusion id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, DependsOnOneCoord (φ · j) := by
    rintro (j | j)
    exacts [(hr j).reindex2 ρ, .coord3 _]
  have hComp20 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ leftAuxInclusion) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : BinaryVector T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.reindex2 ρ).mul (hB.comp φ hφ)).sum2.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (norm_sum_le2 _ _).trans ((sum_norm_binary_array_le (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact norm_mul_le_pow_add (hn _).1 (hn2 _).1
    · rw [add_right_comm]
      rfl
  · change VarsInRange 0 (i + (e + p.f670928)) _
    rw [← add_assoc]
    exact VarsInRange.sum2 fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn2 _).2
  change c + (m + card A + p.cm) * 2 ^ T + Frame2.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).tensorPow_regroup (BinaryVector T → S' →
      F)).reindex_endpoints (splitArrayEquiv _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).weighted_sum2
    (fun z (a b : BinaryVector T → S → F) (u : BinaryVector T → A → F) => L fun g => Sum.elim (join2 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (join2 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_norm_binary_array_le fun _ => (hn _).1).reindex_endpoints (splitArrayEquiv _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [array_eq_indicator_split, mul_assoc]
  · simp only [φ, hComp20, join_comp_left_aux_inclusion, Sum.elim_inl, join_right_aux_restriction]
lemma Box.use (H : ExactReduction s α a f g) (H' : Box Frame2 h i p g) : Box Frame2 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have hComp20 (z : BinaryVector T → ι → F) (a b : BinaryVector T → Empty → F) (g : BinaryVector T) (u : A → F) :
      Sum.elim (join2 z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.of_auxiliary_sum (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).reindex2 ρ) ((hasFamilySizeWithAdvice.of_trivial_valuation hL).reindex2 ρ)
    (fun x => ⟨by simpa using (hs _).norm_from_zero_le, (hs _).f670928⟩)
    (fun c _ => (kernelApprox.refl2 _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').mono_of_span_eq ?_ (add_comm _ _)
  · simp only [hComp20, e z, Subsingleton.elim a b, boolIndicator_true, mul_one]
  · change 0 + p.f670928 ≤ p.f670928 + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box Frame2 h i p f) (H' : Box Frame2 h (i + p.f670928) q g) (hf : ∀ x, IsSign (f x)) (hg : ∀ x, IsSign (g x))
    (hF : Frame2.Flat i (i + (p.f670928 + q.f670928)) h) : Box Frame2 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have hComp20 (z : BinaryVector T → ι ⊕ κ → F) (a b : BinaryVector T → S → F) (u : BinaryVector T → Empty → F) :
      (fun g j => Sum.elim (join2 z a b g) (u g) (ρ j)) = join2 (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.of_auxiliary_sum (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .coord3 _) (hB.reindex2 ρ) (fun x => hn _) (fun c hc => ((hR c hc).reindex_mul_scalar (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').mono_of_span_eq ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [hComp20, Fintype.sum_unique]
    rfl
  · change p.f670928 + q.f670928 ≤ p.f670928 + q.f670928 ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.tensorPow_regroup (H : Box Frame2 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BinaryVector T → ι ⊕ Bool × S → F) → LaurentPoly, hasSizeWithAdvice (p.s + card S) p.α B ∧
    (∀ x, norm2 Frame2.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VarsInRange 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Frame2.s ≤ h →
      kernelApprox Frame2 h i p.f670928 c (fun z (a b : BinaryVector T → S → F) => f z * indicator2 (a =
          b)) fun z a b => B (join2 z a b) := by
  obtain ⟨S₀, _, B, hCardS, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (hCardS.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (BinaryVector T → S → F) ≃ (BinaryVector T → S₀ → F) × (BinaryVector T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (splitArrayEquiv _ S₀ R)
  have hComp20 (z : BinaryVector T → ι → F) (a b : BinaryVector T → S → F) :
      (fun g j => join2 z a b g (ρ j)) = join2 z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * indicator2 ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (IsSign.indicator2 _).f670928⟩, fun c hc => ?_⟩
  · exact ((hB.reindex2 ρ).mul (shifted_coordinate_equality _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact norm_mul_le_pow_add (m := 0) (hn _).1 (by simpa using norm_indicator_le_one _)
  · refine (((hR c hc).tensorPow_regroup (BinaryVector T → R → F)).reindex_endpoints E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, indicator_mul, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [hComp20]
      rfl
end

end
end AuxiliaryTheory.SignedSumProduct
