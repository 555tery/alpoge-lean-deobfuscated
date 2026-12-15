/- Reading edition
Develops probability and functional dependence rules, proves that independent shifts
preserve nondegeneracy, and constructs an independent coupling without increasing
disagreement probability.
-/

module

public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

variable {Γ Δ Θ : Type}

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg
theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := measureReal_mono h
theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B := congrArg prob (funext fun ω => propext (h ω))
theorem prob_eq_zero_of_impossible {A : SampleDomain → Prop} (h : ∀ ω, ¬A ω) : prob A = 0 := by
  rw [prob, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem event_measure_le_add_of_imp_or {A B C : SampleDomain → Prop} {b c : ℝ} (hb : prob B ≤ b) (hc :
    prob C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    prob A ≤ b + c :=
  calc prob A ≤ prob fun ω => B ω ∨ C ω := prob_mono fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ prob B + prob C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem prob_or_le_add {B C : SampleDomain → Prop} {b c : ℝ} (hb : prob B ≤ b) (hc : prob C ≤ c) : prob (fun ω => B ω ∨ C ω) ≤ b + c :=
  event_measure_le_add_of_imp_or hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem prob_ne_comm (Z Z' : SampleDomain → Γ) : prob (fun ω => Z ω ≠ Z' ω) = prob fun ω => Z' ω ≠ Z ω := prob_congr fun _ => ne_comm

macro "prove_determined_by" : tactic =>
  `(tactic| (intro ω ω' h; simp only [pair2, shift2, lift2, project2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem factors_through_self (Z : SampleDomain → Γ) : determinedBy Z Z := fun _ _ h => h
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
    fun _ _ h => congrArg Prod.fst h
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
    fun _ _ h => congrArg Prod.snd h
theorem determined_by_trans {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Z'' : SampleDomain →
    Θ} (h : determinedBy Z Z') (h' : determinedBy Z' Z'') : determinedBy Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem pair_determinedBy_restrict_union {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Z'' : SampleDomain →
    Θ} (h : determinedBy Z Z'') (h' : determinedBy Z' Z'') :
    determinedBy (pair2 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem exists_factor_of_determined_by [Nonempty Γ] {f : SampleDomain → Γ} {Z : SampleDomain →
    Δ} (h : determinedBy f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem determined_by_integer_lift {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) : determinedBy X (lift2 X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem indep_of_determined_left {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain →
    Θ} (h : Indep Z Z') (hY : determinedBy Y Z) : Indep Y Z' :=
  h.mono hY (factors_through_self _)
theorem indep_of_determined_right {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain →
    Θ} (h : Indep Z Z') (hY : determinedBy Y Z') : Indep Z Y :=
  h.mono (factors_through_self _) hY
theorem indep_pair_rotate {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain →
    Θ} (h : Indep Z₁ (pair2 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (pair2 Z₁ Z₂) := (h.box_assoc2 h').1.symm
theorem nondegenerate_pair_linear_forms [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain →
    Δ} (h : Uniform2 E) (h' : Uniform2 E') (hi : Indep E E') :
    Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z)
    (hf : determinedBy f Z) : Uniform2 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := exists_factor_of_determined_by hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.shearMatrix hE fun z => Equiv.addRight (κ z)
theorem nondegenerate_indep_sub [Fintype Γ] [AddCommGroup Γ] {E f : SampleDomain → Γ} {Z : SampleDomain →
    Δ} (hE : Uniform2 E) (h : Indep E Z)
    (hf : determinedBy f Z) : Uniform2 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem nondegenerate_indep_integer_shift {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {V : SampleDomain →
    ℤ} {Z : SampleDomain → Δ} (hX : Uniform2 X) (h : Indep X Z)
    (hV : determinedBy V Z) : Uniform2 (shift2 X V) ∧ Indep (shift2 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem same_law_of_nondegenerate [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') : ApproxEqualJointLaws E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem conditional_indep_of_determined_by {A : SampleDomain → Γ} {B : SampleDomain → Δ} {E : SampleDomain →
    Θ} (h : Indep B A) (hE : determinedBy E A) :
    condIndep A (pair2 B E) E := by
  have lE := h.2.1.of_determined hE
  refine ⟨h.2.1, h.1.pair2 lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | hNonzero
  · have h₁ := (indep_of_determined_right h (pair_determinedBy_restrict_union (factors_through_self A) hE)).2.2 b (c, e')
    have h₂ := (indep_of_determined_right h hE).2.2 b e'
    simp only [pair2, Prod.mk.injEq] at h₁ ⊢
    rw [prob_congr (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      prob_congr (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [pair2, Prod.mk.injEq]
    rw [prob_eq_zero_of_impossible (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h =>
        hNonzero (h.2.1.2.symm.trans h.2.2),
      prob_eq_zero_of_impossible (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hNonzero (h.1.2.symm.trans h.2)]
    ring

theorem exists_indep_coupling_le_error [Fintype Γ] {A : SampleDomain → Δ} {B : SampleDomain → Θ} {V E₀ : SampleDomain →
    Γ} (h : Indep A B) (hV : determinedBy V A)
    (h₀ : Uniform2 E₀) : ∃ E : SampleDomain → Γ, Uniform2 E ∧ Indep (pair2 E A) B ∧
      prob (fun ω => E ω ≠ V ω) ≤ prob fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.pair2 h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [prob]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := exists_independent_fresh_realization (h.1.of_determined hV) h₀ triv I
  have hT : Indep (restrictTo U) (pair2 A B) :=
    indep_of_disjoint_supports (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indep_of_determined_left (hT.box_assoc2 h).1 (pair_determinedBy_restrict_union
      (determined_by_trans hf ?_) (snd_factors_through_pair _ _)), hpr⟩
  exact pair_determinedBy_restrict_union (pair_determinedBy_restrict_union (fun _ _ _ =>
      rfl) (determined_by_trans hV (snd_factors_through_pair _ _))) (fst_factors_through_pair _ _)

theorem integer_lift_cast_eq {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : ((lift2 X ω :
    ℤ) : ZMod q) = X ω := by simp [lift2]
theorem integer_lift_nonneg {q : ℕ} (X : SampleDomain → ZMod q) (ω : SampleDomain) : (0 : ℝ) ≤ (lift2 X ω : ℝ) := by simp [lift2]
theorem integer_lift_le_modulus {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : (lift2 X ω : ℝ) ≤ q := by
  rw [lift2, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_integerLift_le_modulus {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : |(lift2 X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (integer_lift_nonneg X ω)]
  exact integer_lift_le_modulus X ω

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
