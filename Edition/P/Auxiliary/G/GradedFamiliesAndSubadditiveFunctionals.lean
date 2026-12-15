/- Reading edition
Packages labeled graded families with multiplication and restriction, constructs a cone of
monotone subadditive functionals, and converts normalized multiplicative members into
graded valuations.
-/

module

public import P.Auxiliary.G.GradedValuationBoundsAndUltralimits
public import Q.AdditionalResults.M.MultiplicativeFunctionalsOnCones

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory

structure LabeledGradedFamily (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [fintypeLeft : Fintype Z]
  [fintypeRight : Fintype W]
  [fintypeVertex : Fintype V]
  [decEqVertex : DecidableEq V]
  [coordinateInstance : ∀ v, Fintype (X v)]
  T : StructuralData B Z W V X
  y : V → P

attribute [instance] LabeledGradedFamily.fintypeLeft LabeledGradedFamily.fintypeRight LabeledGradedFamily.fintypeVertex
    LabeledGradedFamily.decEqVertex LabeledGradedFamily.coordinateInstance

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem gradedOuterProduct_add_right {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : StructuralData B Z' W' V' X')
    (S T : StructuralData B Z W V X) : gradedOuterProduct U (S + T) = gradedOuterProduct U S + gradedOuterProduct U T := by
  funext z w x; simp only [gradedOuterProduct, tensorProduct, Pi.add_apply, mul_add]

theorem scalar_restricts_of_ne_zero [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty →
    P) : LocallyRestricts (scalarFamily B c) y (scalarFamily B c') y :=
  LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (DependsOnlyOnLabel.compare_of_coordinate_dependence (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [scalarFamily, StructuralData.trivialGrading, applyKernel, h]

namespace LabeledGradedFamily

instance : Mul (LabeledGradedFamily P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, sumFamily S.X T.X, gradedOuterProduct S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (LabeledGradedFamily P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, scalarFamily B 1, Empty.elim⟩⟩

abbrev withTensor (S : LabeledGradedFamily P B) (T : StructuralData B S.Z S.W S.V S.X) : LabeledGradedFamily P B :=
    ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : LabeledGradedFamily P B) : Prop := LocallyRestricts S.T S.y T.T T.y

def size (S : LabeledGradedFamily P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : LabeledGradedFamily P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := LocallyRestricts.trans h h'
theorem Le.mul_left2 (h : S.Le T) (U : LabeledGradedFamily P B) : (U * S).Le (U * T) := LocallyRestricts.outerProduct_left h
theorem mul_comm_le (S T : LabeledGradedFamily P B) : (S * T).Le (T * S) := LocallyRestricts.outerProduct_comm
theorem Le.mul_right2 (h : S.Le T) (U : LabeledGradedFamily P B) : (S * U).Le (T * U) := LocallyRestricts.outerProduct_right h

theorem mul_assoc_le (S T U : LabeledGradedFamily P B) : (S * T * U).Le (S * (T * U)) :=
  LocallyRestricts.reindex_pullback (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => exists_pow_eval_lower_bound (fun v => a (.inl (.inl v))) (exists_pow_eval_lower_bound (fun v =>
        a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem le_mul_assoc (S T U : LabeledGradedFamily P B) : (S * (T * U)).Le (S * T * U) :=
  (mul_comm_le ..).trans <| ((mul_comm_le T U).mul_right2 S).trans <| (mul_assoc_le U T S).trans <|
    (mul_comm_le ..).trans ((mul_comm_le T S).mul_right2 U)

theorem mul_left_comm_le (S T U : LabeledGradedFamily P B) : (S * (T * U)).Le (T * (S * U)) :=
  (le_mul_assoc ..).trans (((mul_comm_le S T).mul_right2 U).trans (mul_assoc_le ..))

theorem mul_one_le (S : LabeledGradedFamily P B) : (S * 1).Le S :=
  LocallyRestricts.reindex_pullback (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem le_mul_one (S : LabeledGradedFamily P B) : S.Le (S * 1) :=
  LocallyRestricts.reindex_pullback (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => exists_pow_eval_lower_bound a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem one_mul_le (S : LabeledGradedFamily P B) : (1 * S).Le S := (mul_comm_le ..).trans (mul_one_le S)
theorem le_one_mul (S : LabeledGradedFamily P B) : S.Le (1 * S) := (le_mul_one S).trans (mul_comm_le ..)

theorem single_entry_le_one [Nonempty P] (S : LabeledGradedFamily P B) (i c) : (S.withTensor (int_matrix_ext_of_mod_mul_vec i c)).Le 1 :=
  (single_entry_restricts_scalar i c S.y Empty.elim).trans (scalar_restricts_of_ne_zero c one_ne_zero _)

theorem one_le_height [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := graded_ne_zero_iff.1 h
  (scalar_restricts_of_ne_zero 1 h _).trans (scalar_entry_restricts S.T S.y Empty.elim z w x)

end LabeledGradedFamily

structure IsMonotoneSubadditive (f : LabeledGradedFamily P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : LabeledGradedFamily P B) (T T' : StructuralData B S.Z S.W S.V S.X), f (S.withTensor (T + T')) ≤
      f (S.withTensor T) + f (S.withTensor T')

theorem IsMonotoneSubadditive.congr {f : LabeledGradedFamily P B → ℝ} (h : IsMonotoneSubadditive f) {S T :
    LabeledGradedFamily P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem IsMonotoneSubadditive.le_size_add_one_mul [Nonempty P] {f : LabeledGradedFamily P B →
    ℝ} (h : IsMonotoneSubadditive f) (S : LabeledGradedFamily P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.withTensor (∑ i ∈ t, int_matrix_ext_of_mod_mul_vec i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.withTensor 0) 1 LocallyRestricts.topPath
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.single_entry_le_one i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← eq_sum_single_entries] at this

theorem monotoneSubadditiveCone [Nonempty P] : TensorRestrictions.Cone (fun S : LabeledGradedFamily P B =>
    (S.size + 1 : ℝ)) {f | IsMonotoneSubadditive f} where
  closed := by
    have : {f : LabeledGradedFamily P B → ℝ | IsMonotoneSubadditive f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T,
        ⋂ _ : LabeledGradedFamily.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : LabeledGradedFamily P B, ⋂ T, ⋂ T', {f | f (S.withTensor (T + T')) ≤ f (S.withTensor T) + f (S.withTensor T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.mul_left2 U), fun S T T' => by
    have := hf.3 (U * S) (gradedOuterProduct U.T T) (gradedOuterProduct U.T T')
    rwa [← gradedOuterProduct_add_right] at this⟩
  comm f hf S T U := IsMonotoneSubadditive.congr hf (LabeledGradedFamily.mul_left_comm_le ..) (LabeledGradedFamily.mul_left_comm_le ..)
  one f hf S := IsMonotoneSubadditive.congr hf S.mul_one_le S.le_mul_one
  rowSchedule f hf U := ⟨hf.1 U, IsMonotoneSubadditive.le_size_add_one_mul hf U⟩

theorem exists_gradedValuation_of_mul [Nonempty P] {G : ℝ} (hG : 0 < G) {g : LabeledGradedFamily P B →
    ℝ} (h : IsMonotoneSubadditive g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : GradedValuation P B G, ∀ S : LabeledGradedFamily P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : LabeledGradedFamily P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (LabeledGradedFamily.one_le_height hS))
  have hLeMono : ∀ S T : LabeledGradedFamily P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (LocallyRestricts.ne_zero_of_ne_zero H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => hLeMono ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (LocallyRestricts.of_rat_restricts H) hS,
    fun y H hS => hLeMono ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (LocallyRestricts.of_forwardStep H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (tensor_ne_zero hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (tensor_restricts_outerProduct S T y) (outerProduct_restricts_tensor S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (hLeMono ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (push_restricts f T y)
        ((locally_restricts_push f T y).ne_zero_of_ne_zero hT))
      (hLeMono ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (locally_restricts_push f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : LabeledGradedFamily.Le ⟨_, _, _, _, StructuralData.trivialGrading B T, y⟩ 1 :=
      LocallyRestricts.of_grade_equiv_and_local_kernel (T := scalarFamily B 1) (fun _ => .refl _) (fun _ _ =>
          id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (DependsOnlyOnLabel.compare_of_coordinate_dependence (p := p) fun a a' _ _ H _ => congrArg T (funext fun v =>
            H v (hp v))) fun _ _ _ => by
          simp [scalarFamily, StructuralData.trivialGrading, applyKernel]
    rw [h.congr this (LabeledGradedFamily.one_le_height hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : StructuralData B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
