/- Reading edition
Constructs extensions of tensor valuations to additional labels dominated by weighted
averages of relabelings and gives conditions for preserving asymptotic monotonicity.
-/

module

public import P.Auxiliary.L.LogComplexityFunctionals
public import P.Auxiliary.W.WeightedMarginalFunctionalExtension

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.TensorValuationExtension

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def mean2 (F : TensorValuation P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : LabeledTensor (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x

variable (F : TensorValuation P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem firstMoment_nonneg (hw : ∀ ω, 0 ≤ w ω) (x : LabeledTensor (P ⊕ Z)) : 0 ≤ mean2 F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (TensorValuation.nonneg2 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem firstMoment_push (x : LabeledTensor (P ⊕ Z)) : mean2 F w σ (mkLabeled (push x.y x.T) id) = mean2 F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.comap2 (Sum.elim id (σ ω))).push' x.y x.T id)

theorem firstMoment_tensor {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    mean2 F w σ (mkLabeled (tensor2 S T) id) = mean2 F w σ (mkLabeled S id) + mean2 F w σ (mkLabeled T id) := by
  simp only [mean2, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (TensorValuation.mul _ S T id hS hT)

theorem firstMoment_one : mean2 F w σ (mkLabeled (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.comap2 (Sum.elim id (σ ω))).scaleParameter (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : diagonalIndicator (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [diagonalIndicator]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem val_marginal_le_relabel [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (mkLabeled (Place2.contractRight f W) id) ≤ F.val (mkLabeled W (Sum.elim id s)) := by
  refine le_trans ?_ (F.upper_companion (S := Place2.ignoreExtra Z (Place2.contractRight f W))
      (ignoreExtra_marginal_restricts f W) (Sum.elim id s))
  exact F.val_le_of_factorization (Sum.elim id s) (Place2.contractRight f W) (Place2.ignoreExtra Z
      (Place2.contractRight f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem val_marginal_le_firstMoment [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (mkLabeled (Place2.contractRight f W) id) ≤ mean2 F w σ (mkLabeled W id) :=
  calc F.val (mkLabeled (Place2.contractRight f W) id) = ∑ ω, w ω * F.val (mkLabeled (Place2.contractRight f
      W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (val_marginal_le_relabel F f W (σ                               ω)) (hw ω)

def firstMomentWeights (w : Ω → ℝ) (G : ℝ) : Set (TensorRestrictions.FiniteTensor ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (mean2 F w σ (mkLabeled b.1.f id) / G) ≤ b.2)}

theorem firstMomentWeights_admissible [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    AdmissibleBounds (F.expWeight id G) (firstMomentWeights F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (mean2 F w σ (mkLabeled (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [firstMoment_one, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (mean2 F w σ (mkLabeled (tensor2 b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [firstMoment_tensor F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold TensorValuation.expWeight
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [Place2.contractRight, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (val_marginal_le_firstMoment F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem mul_log_expWeight_push {G : ℝ} (hG : 0 < G) (x : LabeledTensor P) :
    G * Real.log (F.expWeight id G (TensorRestrictions.ofFunction (push x.y x.T))) = F.val x := by
  have hx : F.val (mkLabeled (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold TensorValuation.expWeight
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem exists_finite_firstMoment_extension [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.g_nonneg2 (id : P → P)]
  obtain ⟨φ, hφ, hu, hPhiAux⟩ := (firstMomentWeights_admissible F σ hw hw1 hs).exists_separating_functional
      (F.expWeight_isValuation id (by linarith) hs)
  obtain ⟨G, hG⟩ := TensorValuation.exists_of_log_valuation hφ
  refine ⟨G.scale_transfer_props _ hs.le, TensorValuation.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← mul_log_expWeight_push F hs x, ← hPhiAux]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (mkLabeled T x.y)) hT).trans (G.zero _)
      rw [TensorValuation.scale_val, this, mul_zero]
      exact firstMoment_nonneg F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hT x.y)
      have hle := hu (TensorRestrictions.ofFunction (push x.y x.T), Real.exp (mean2 F w σ (mkLabeled (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [TensorValuation.scale_val, hG, ← le_div_iff₀' hs, ← firstMoment_push,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.one_le_height _ t ht))]
      exact hle

end finite

structure FirstMomentExtensionClass (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : TensorValuation Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.comap2 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : TensorValuation P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧ G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x

theorem FirstMomentExtensionClass.coordinateSubmodule [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q →
    Prop} (h𝒞 : FirstMomentExtensionClass w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧
      (∀ x : LabeledTensor P, (∀ v, .inl (x.y v) ∈ s) → (G.comap2 Sum.inl).val x = F.val x) ∧
      ∀ x : LabeledTensor (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ mean2 F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.comap2 ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.comap2 τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.comap2 τ).comap2 Sum.inl).val x = (G.comap2 Sum.inl).val (mkLabeled x.T (ρ ∘ x.y)) := rfl
      _ = F.val (mkLabeled x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (mkLabeled x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have hXAtV := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at hXAtV
      · exact hρ p hXAtV
      · simp [ι, τ, hXAtV]
    exact congrArg (fun y => w ω * F.val (mkLabeled x.T y)) e

theorem eventually_labels_mem {Q : Type} (x : LabeledTensor Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem FirstMomentExtensionClass.exists_extension_preserving_asymp [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q →
    Prop} (h𝒞 : FirstMomentExtensionClass w 𝒞) (hmem : 𝒞 F) :
    ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.AsympMonotone O) →
        G.AsympMonotone O) ∧ G.comap2 Sum.inl = F ∧
      ∀ x, G.val x ≤ mean2 F w σ x := by
  classical
  choose H hH hF hle using h𝒞.coordinateSubmodule F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have hValEventuallyLe : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ mean2 F w σ x := fun x =>
    ((eventually_labels_mem x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, hValLimit⟩ := TensorValuation.exists_ultralimit 𝒰 H fun p q => ⟨_, (hValEventuallyLe _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => hValLimit O (.of_forall fun s => h _ (hH s)), TensorValuation.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (hValEventuallyLe x)⟩
  refine tendsto_nhds_unique (hG (mkLabeled x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((eventually_labels_mem (mkLabeled x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem exists_firstMoment_extension_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x :=
  have all : FirstMomentExtensionClass w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (exists_finite_firstMoment_extension F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.exists_extension_preserving_asymp F σ trivial).imp fun _ h => h.2

theorem exists_asymp_extension_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : TensorValuation (P ⊕ Z), (∀ O,
    F.AsympMonotone O → G.AsympMonotone O) ∧
    G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x := by
  rcases isEmpty_or_nonempty Ω with hOmegaEmpty | ⟨⟨wordValues⟩⟩
  · simp at hw1
  refine ⟨F.comap2 (Sum.elim id (σ wordValues)), fun O h => TensorValuation.AsympMonotone.comap2 h _,
      TensorValuation.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (TensorValuation.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (mkLabeled x.T y)) (Subsingleton.elim ..)

theorem exists_firstMoment_extension_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x :=
  (exists_asymp_extension_empty F σ hw1).imp fun _ h => h.2

end AuxiliaryTheory.TensorValuationExtension
