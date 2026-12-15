/- Reading edition
Defines graded restrictions through weighted grade maps and local kernels, proves
transitivity, and establishes compatibility with finite sums and outer products.
-/

module

public import P.Auxiliary.G.GradedTensorFamiliesAndValuations
public import P.Auxiliary.L.LocalKernelsAndTensorValuations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def exists_pow_eval_lower_bound (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, sumFamily X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem appendCoordinates_inl (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : exists_pow_eval_lower_bound a b (.inl v) = a v := rfl
@[simp] theorem appendCoordinates_inr (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : exists_pow_eval_lower_bound a b (.inr v) = b v := rfl

def sumAssignmentEquiv (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, sumFamily X X' p where
  toFun a := exists_pow_eval_lower_bound a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_appendCoordinates {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, sumFamily X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (exists_pow_eval_lower_bound a b) := by
  rw [← (sumAssignmentEquiv X X').sum_comp, Fintype.sum_prod_type]; rfl

def tensorProduct (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, sumFamily X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def gradedOuterProduct (S : StructuralData B Z W V X) (T : StructuralData B Z' W' V' X') : StructuralData B (Z × Z')
    (W × W') (V ⊕ V') (sumFamily X X') :=
  fun z w => tensorProduct (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem graded_ne_zero_iff {T : StructuralData B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem outerProduct_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tensorProduct S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨exists_pow_eval_lower_bound a b, mul_ne_zero ha hb⟩

theorem gradedOuterProduct_ne_zero {S : StructuralData B Z W V X} {T : StructuralData B Z' W' V' X'} (hS :
    S ≠ 0) (hT : T ≠ 0) : gradedOuterProduct S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := graded_ne_zero_iff.1 hS
  obtain ⟨z', w', b, hb⟩ := graded_ne_zero_iff.1 hT
  exact graded_ne_zero_iff.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), exists_pow_eval_lower_bound a b, mul_ne_zero ha hb⟩

theorem trivialGrading_ne_zero_iff {T : (∀ v, X v) → ℚ} : StructuralData.trivialGrading B T ≠ 0 ↔ T ≠ 0 := by
  rw [graded_ne_zero_iff, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem trivialGrading_zero : StructuralData.trivialGrading B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def weightedGradeMap (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : StructuralData B Z W V X) :
    StructuralData B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem weightedGradeMap_forwardStep (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : StructuralData B Z W V X) :
    (weightedGradeMap f κ c T).ForwardStep T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem grade_restricts_iff_exists_weighted_map {S : StructuralData B Z'' W' V X} {T : StructuralData B Z W V X} :
    S.ForwardStep T ↔ ∃ f κ c, S = weightedGradeMap f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ weightedGradeMap_forwardStep f κ c T⟩

omit [Fintype Z''] in
theorem weightedGradeMap_comp (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : StructuralData B Z W V X) :
    weightedGradeMap f' κ' c' (weightedGradeMap f κ c T) = weightedGradeMap (fun b z => f' b (f b z)) (fun b z w =>
        κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext extend3 w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [weightedGradeMap, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem weightedGradeMap_equiv_apply (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : StructuralData B Z W V X) (z w x) :
    weightedGradeMap (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [weightedGradeMap, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem weightedGradeMap_add (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : StructuralData B Z W V X) :
    weightedGradeMap f κ c (S + T) = weightedGradeMap f κ c S + weightedGradeMap f κ c T := by
  funext z w x
  simp only [weightedGradeMap, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem weightedGradeMap_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    weightedGradeMap f κ c (0 : StructuralData B Z W V X) = 0 := by
  funext z w x; simp [weightedGradeMap]

theorem weightedGradeMap_unit (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : StructuralData B Z W V X) :
    weightedGradeMap f κ c T = StructuralData.trivialGrading B (T.weightedContraction (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [weightedGradeMap, StructuralData.trivialGrading, StructuralData.weightedContraction]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def applyGradedKernel (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : StructuralData B Z W V X) : StructuralData B Z W V'' X'' :=
    fun z w => applyKernel K (T z w)

omit [Fintype Z''] in
theorem weightedGradeMap_applyGradedKernel (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : StructuralData B Z W V X) :
    weightedGradeMap f κ c (applyGradedKernel K T) = applyGradedKernel K (weightedGradeMap f κ c T) := by
  funext z w x
  simp only [weightedGradeMap, applyGradedKernel, applyKernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def LocallyRestricts (S : StructuralData B Z'' W' V'' X'') (y' : V'' → P) (T : StructuralData B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = applyGradedKernel K (weightedGradeMap f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem applyGradedKernel_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : applyGradedKernel K (0 : StructuralData B Z W V X) = 0 :=
  funext fun _ => funext fun _ => applyKernel_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem applyGradedKernel_add (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : StructuralData B Z W V X) :
    applyGradedKernel K (S + T) = applyGradedKernel K S + applyGradedKernel K T :=
  funext fun _ => funext fun _ => applyKernel_add K _ _

omit [Fintype Z''] in
theorem gradedOuterProduct_weightedGradeMap {U : StructuralData B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B →
    Z → W' → W) (c : B → Z → W' → ℚ)
    (T : StructuralData B Z W V X) : gradedOuterProduct U (weightedGradeMap f κ c T) = weightedGradeMap (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (gradedOuterProduct U T) := by
  classical
  funext z w x
  simp only [gradedOuterProduct, tensorProduct, weightedGradeMap, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem outerProduct_applyKernel (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    tensorProduct U (applyKernel K T) = applyKernel (fun (a : ∀ p, sumFamily X' X'' p) (b : ∀ p, sumFamily X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (tensorProduct U T) := by
  funext a
  simp only [tensorProduct, applyKernel, sum_appendCoordinates, appendCoordinates_inl, appendCoordinates_inr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace LocallyRestricts
variable {S : StructuralData B Z'' W'' V'' X''} {T : StructuralData B Z W V X} {U : StructuralData B Z' W' V' X'}
    {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem topPath : LocallyRestricts (0 : StructuralData B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem ne_zero_of_ne_zero (h : LocallyRestricts S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, weightedGradeMap_zero, applyGradedKernel_zero])

theorem trans (h : LocallyRestricts S y'' T y) (h' : LocallyRestricts T y U y') : LocallyRestricts S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.ne_zero_of_ne_zero h0
  obtain ⟨-, -, x₀, -⟩ := graded_ne_zero_iff.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [weightedGradeMap_applyGradedKernel, weightedGradeMap_comp]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => applyKernel_comp ..⟩

theorem of_grade_equiv_and_local_kernel (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      applyKernel K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : LocallyRestricts S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, applyGradedKernel, applyKernel, weightedGradeMap_equiv_apply, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem reindex_pullback (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : IsLocalMap y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : LocallyRestricts S y'' T y := by
  classical
  refine of_grade_equiv_and_local_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, applyKernel]

theorem of_local_kernel {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : LocallyRestricts (applyGradedKernel K T) y'' T y :=
  of_grade_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [applyGradedKernel]

theorem of_forwardStep {S : StructuralData B Z'' W'' V X} (h : S.ForwardStep T) : LocallyRestricts S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := grade_restricts_iff_exists_weighted_map.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [applyGradedKernel, applyKernel]

theorem of_rat_restricts {Y : V → Type} {S : StructuralData B Z W V Y} (h : S.RatRestricts T) : LocallyRestricts S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = applyGradedKernel (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ of_local_kernel (Loc.coordinate_product y L)

theorem trivialGrading_of_ratRestricts {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : AuxiliaryTheory.RatRestricts S T) :
    LocallyRestricts (StructuralData.trivialGrading B S) y (StructuralData.trivialGrading B T) y :=
  let ⟨L, h⟩ := h; of_rat_restricts ⟨L, fun _ _ => h⟩

theorem weightedContraction (u : B → Z → W) (θ : B → Z → ℚ) : LocallyRestricts (StructuralData.trivialGrading B
    (T.weightedContraction u θ)) y T y :=
  of_forwardStep (grade_restricts_iff_exists_weighted_map.2 ⟨_, _, _, (weightedGradeMap_unit (fun _ _ =>
      ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem decompose_add2 {T' : StructuralData B Z W V X} (h : LocallyRestricts S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ LocallyRestricts R y'' T y ∧ LocallyRestricts R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, topPath, topPath⟩
  · exact ⟨_, _, by rw [weightedGradeMap_add, applyGradedKernel_add], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem decompose_sum2 {ι : Type} (s : Finset ι) {T : ι → StructuralData B Z W V X} (h : LocallyRestricts S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → StructuralData B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, LocallyRestricts (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => topPath⟩
  refine ⟨fun i => applyGradedKernel K (weightedGradeMap f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [weightedGradeMap_zero, applyGradedKernel_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, weightedGradeMap_add, applyGradedKernel_add, ih]

theorem outerProduct_left (h : LocallyRestricts S y'' T y) : LocallyRestricts (gradedOuterProduct U S)
    (Sum.elim y' y'') (gradedOuterProduct U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [gradedOuterProduct, tensorProduct])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), IsLocalMap (Sum.elim y' w) y'
      fun (a : ∀ p, sumFamily X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), IsLocalMap (Sum.elim y' w) w
      fun (a : ∀ p, sumFamily X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).pullback2 (l y) (l y'')).mul
    (hK.pullback2 (r y) (r y'')), Eq.trans ?_ (congrArg _ (gradedOuterProduct_weightedGradeMap f κ c T))⟩
  funext z w
  exact outerProduct_applyKernel ..

theorem outerProduct_comm : LocallyRestricts (gradedOuterProduct T U) (Sum.elim y y') (gradedOuterProduct U T) (Sum.elim y' y) :=
  reindex_pullback (.prodComm ..) Prod.swap (g := fun a => exists_pow_eval_lower_bound (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem outerProduct_right [Fintype W'] (h : LocallyRestricts S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : LocallyRestricts (gradedOuterProduct S U) (Sum.elim y'' y') (gradedOuterProduct T U) (Sum.elim y y') :=
  outerProduct_comm.trans (h.outerProduct_left.trans outerProduct_comm)

end LocallyRestricts

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
