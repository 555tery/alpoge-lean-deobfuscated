/- Reading edition
Defines attaching extra labeled coordinates to configurations and the induced refinement
relations, proving compatibility with scaling, products and blocks, and that refinements
change expectation values by controlled exponential factors.
-/

module

public import P.Auxiliary.U.UltrafilterBreakpointConfigurations
public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
import P.Auxiliary.C.CompatibilityLabelExtensionBounds
import P.Auxiliary.F.FiniteCompatibilityExpansions

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def Compatibility.attach2 (e : Compatibility A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (component2 : ∀ p, A → M p)
    (q : Q → EuclideanPlane) : Compatibility A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  coordinateInstance := Sum.rec e.coordinateInstance inferInstance
  T ω z := if ∀ p, z (.inr p) = component2 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

def Compatibility.IsAttachRefinement (e' e : Compatibility A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane),
    e'.Reaches (e.attach2 M component2 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = component2 p ω

def Compatibility.IsBoundedAttach (R : ℝ) (e' e : Compatibility A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlane), (∀ p, ‖q p‖ ≤ R) ∧ e'.Reaches (e.attach2 (fun _ => Unit) (fun _ _ => ()) q)

namespace Compatibility
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem attach_T (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω z) :
    (e.attach2 M component2 q).T ω z = ratIndicator (∀ p, z (.inr p) = component2 p ω) * e.T ω fun l =>
        z (.inl l) := ite_eq_rat_indicator_mul _

private theorem attach_weight (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (z) :
    (e.attach2 M component2 q).UpperStack z = e.UpperStack fun l => z (.inl l) := by
  refine congrArg (· + e.w0) ((Fintype.sum_sum_type fun l => (e.attach2 M component2 q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def extendAssignment (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.attach2 M component2 q).X l := Sum.rec y fun p => component2 p ω

private theorem upperStack_extendAssignment (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω y) :
    (e.attach2 M component2 q).UpperStack (extendAssignment e component2 q ω y) = e.UpperStack y := attach_weight ..

private theorem HasPointExpansion.point_expansion_of_attach {P : A → Type} [∀ ω, Fintype (P ω)] {e :
    Compatibility A} {n c} (h : e.HasPointExpansion (P := P) n c)
    (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    (e.attach2 M component2 q).HasPointExpansion (fun ω y => extendAssignment e component2 q ω (n ω y)) c := fun ω x => by
  refine (attach_T ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem reduces_attach (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    e.Reaches (e.attach2 M component2 q) :=
  ((HasPointExpansion.self e).compare_of_coordinate_dependence ((HasPointExpansion.self e).point_expansion_of_attach
      component2 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (upperStack_extendAssignment ..).ge).commutant_bound_of_pow_sub fun l => .inr ⟨.inl l, rfl⟩

private theorem attach_mul {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : Compatibility A) (f : Compatibility B)
    (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (rightLabelMap : ∀ p, B → M' p) (q' : Q' →
        EuclideanPlane) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → component2 p ω.1 = component2 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → rightLabelMap p ω.2 = rightLabelMap p ω'.2) :
    ((e.attach2 M component2 q).mul (f.attach2 M' rightLabelMap q')).Reaches ((e.mul f).attach2 N lb (Sum.elim q q')) := by
  refine ((((HasPointExpansion.self e).point_expansion_of_attach component2 q).mul ((HasPointExpansion.self
      f).point_expansion_of_attach rightLabelMap q')).compare_of_coordinate_dependence
    (((HasPointExpansion.self e).mul (HasPointExpansion.self f)).point_expansion_of_attach lb _) ?_ fun ω y =>
        le_of_eq ?_).commutant_bound_of_pow_sub ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [upper_stack_join, upperStack_extendAssignment, upperStack_extendAssignment, upperStack_extendAssignment, upper_stack_join]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem attach_matrixBlock (a : ι → Compatibility A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (component2 : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ component2 i p ω.2 = component2 i p ω'.2) :
    (matrixBlock fun i => (a i).attach2 (M i) (component2 i) (q i)).Reaches ((matrixBlock a).attach2 N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).attach2 (M i) (component2 i) (q i)
  have hCopyIndex (i l j ω) (y : ∀ l, (a j).X l) :
      copyIndex a' j (extendAssignment (a j) (component2 j) (q j) ω y) (some ⟨i, .inl l⟩) = copyIndex a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (copy_index_same (a := a') _ _).trans (copy_index_same y l).symm
    · exact (copy_index_ne (a := a') _ hj _).trans (copy_index_ne y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      copyIndex a' i (extendAssignment (a i) (component2 i) (q i) ω y) (some ⟨i, .inr p⟩) = some (component2 i p ω) :=
          copy_index_same (a := a') _ _
  refine ((HasPointExpansion.matrixBlock fun i => (HasPointExpansion.self (a i)).point_expansion_of_attach
      (component2 i) (q i)).compare_of_coordinate_dependence
    ((HasPointExpansion.matrixBlock fun i => HasPointExpansion.self (a i)).point_expansion_of_attach lb _) ?_ fun ω y =>
        le_of_eq ?_).commutant_bound_of_pow_sub ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (hCopyIndex i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (hCopyIndex i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (copy_index_ne (a := a') _ (Ne.symm hj) _).trans (copy_index_ne (a := a') _ hj'.symm _).symm
  · exact (upper_stack_copy_index (a := a') _).trans ((upperStack_extendAssignment ..).trans
      ((upperStack_extendAssignment ..).trans (upper_stack_copy_index y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem exists_joint_readout (e : Compatibility A) {N : Type} [Nonempty N] (component2 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = component2 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = component2 ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = component2 ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end Compatibility

section
set_option linter.unusedSectionVars false
theorem Compatibility.Reaches.toAttachRefinement {e e' : Compatibility A} (h : e'.Reaches e) : e'.IsAttachRefinement e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (Compatibility.reduces_attach ..),
    fun p => p.elim⟩
theorem Compatibility.Reaches.toBoundedAttach {e e' : Compatibility A} (h : e'.Reaches e) (R : ℝ) : e'.IsBoundedAttach R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (Compatibility.reduces_attach ..)⟩
theorem Compatibility.IsAttachRefinement.up {e e' : Compatibility A} (h : e'.IsAttachRefinement e) (c : ℝ) :
    (e'.up c).IsAttachRefinement (e.up c) :=
  let ⟨Q, _, M, _, component2, q, h, hq⟩ := h
  ⟨Q, _, M, _, component2, q, h.up le_rfl, hq⟩
theorem Compatibility.IsBoundedAttach.up {R : ℝ} {e e' : Compatibility A} (h : e'.IsBoundedAttach R e) (c :
    ℝ) : (e'.up c).IsBoundedAttach R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem Compatibility.IsAttachRefinement.mul {e e' : Compatibility A} {f f' : Compatibility B} (h :
    e'.IsAttachRefinement e) (h' : f'.IsAttachRefinement f) :
    (e'.mul f').IsAttachRefinement (e.mul f) := by
  obtain ⟨Q, _, M, _, component2, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, rightLabelMap, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (component2 p ω.1)) fun p ω => some (rightLabelMap p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (Compatibility.attach_mul e f component2 q rightLabelMap q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (Compatibility.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (Compatibility.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem Compatibility.IsBoundedAttach.mul {R : ℝ} {e e' : Compatibility A} {f f' : Compatibility B} (h :
    e'.IsBoundedAttach R e) (h' : f'.IsBoundedAttach R f) :
    (e'.mul f').IsBoundedAttach R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (Compatibility.attach_mul e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem Compatibility.matrixBlock2 {a a' : ι → Compatibility A} (h : ∀ i, (a' i).IsAttachRefinement (a i)) :
    (matrixBlock a').IsAttachRefinement (matrixBlock a) := by
  choose Q _ M _ component2 q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (component2 p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (matrix_block_mono2 h).trans
    (attach_matrixBlock a component2 q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (component2 i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have hEq15 : ω'.1 = i := not_not.1 fun hEq15 => by cases e'.trans (ite_eq_right hEq15)
    exact ⟨hEq15, Option.some.inj (e'.trans (ite_eq_left hEq15))⟩
  · obtain ⟨r', hr'⟩ := exists_joint_readout (matrixBlock a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := exists_copy_index_of_tensor_ne_zero hx
      by_cases hj : j = i
      · subst hj
        rw [matrix_block_tensor_copy_index] at hx
        exact (congrArg _ (copy_index_same y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (copy_index_ne y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ)
include hG

private theorem ex_attach_le {M Q : Type} [Fintype M] [Fintype Q] (component2 : A → M) (q : Q → EuclideanPlane) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = component2 ω) {δ : ℝ}
    (hδ : halfSupportIntegral2 (u.d '' S ∪ Set.range q) ≤ halfSupportIntegral2 (u.d '' S) + δ) :
    (contract2 s t (u.attach2 (fun _ => M) (fun _ => component2) q) k).ex F G ≤
      (contract2 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨wordValues⟩⟩
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (WeightedTensor.ex_nonneg ..) (Real.exp_pos _).le
  let a := contract2 s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => component2 wordValues) r
  have hc : a.LabelsAgreeOnSupport S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hWitness : ∀ v ∈ S', c v (z v) = component2 α := fun v hWitness => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hWitness).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (hWitness v h).trans (hWitness w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, hWitness⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hWitness).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (contract2 s t (u.attach2 (fun _ => M) (fun _ => component2) q) k).Reaches (a.extendAssignment (.inr l₀)
      (c (.inr l₀)) q) := by
    refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((ite_eq_rat_indicator_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (Compatibility.attach_T ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => ratIndicator (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((kernel_pair_upper_stack ..).trans (Eq.symm ((WeightedTensor.upper_stack_attach_copies ..).trans
        ((kernel_pair_upper_stack ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (Compatibility.attach_weight u (fun _ => component2) q fun l => z (.inr l)).symm
  refine (h₁.ex_le F hG).trans ((WeightedTensor.ex_copy_label_le F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, Set.Sum.elim_range, hS']
  have h₂ := WeightedTensor.ex_nonneg F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem ex_le_of_attachRefinement {u' : Compatibility A} (h : u'.IsAttachRefinement u) :
    (contract2 s t u' k).ex F G ≤ (contract2 s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, component2, q, h, hq⟩ := h
  refine ((kernel_pair_mono (Compatibility.Reaches.refl2 t) h k).ex_le F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨wordValues⟩⟩
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact WeightedTensor.ex_nonneg ..
  suffices H : ∀ D : Finset Q, (contract2 s t (u.attach2 M (D.piecewise component2 fun p _ => component2 p wordValues) q) k).ex F G ≤
      (contract2 s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (kernel_pair_forward_of_loc (Compatibility.Loc.refl2 t) (((Compatibility.HasPointExpansion.self
        u).point_expansion_of_attach _ q).compare_of_coordinate_dependence (Compatibility.HasPointExpansion.self u) ?_
      fun _ _ => (Compatibility.upperStack_extendAssignment ..).le) k).commutant_bound_of_pow_sub.ex_le F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise component2 fun p _ => component2 p wordValues
    have hBounded : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := ex_attach_le (F := F) (s := s) hG t (u.attach2 M lb q) k (component2 p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => component2 p wordValues) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((Compatibility.attach_T ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.attach2 M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← halfPerimeter_convexHull hBounded]
        exact halfPerimeter_mono (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 hBounded))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((kernel_pair_forward_of_loc (Compatibility.Loc.refl2 t)
        (((Compatibility.HasPointExpansion.self u).point_expansion_of_attach _ q).compare_of_coordinate_dependence
      (((Compatibility.HasPointExpansion.self u).point_expansion_of_attach lb q).point_expansion_of_attach _ _) ?_ fun _ _ =>
          le_of_eq ?_) k).commutant_bound_of_pow_sub.ex_le F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise component2 (fun p _ => component2 p wordValues) p' ω =
          (insert p D).piecewise component2 (fun p _ => component2 p wordValues) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [Compatibility.upperStack_extendAssignment, Compatibility.upperStack_extendAssignment, Compatibility.upperStack_extendAssignment]

private theorem ex_matrixBlock_bounded_le {R : ℝ} (hR : 0 ≤ R) {a a' : ι → Compatibility A} (h : ∀ i, (a' i).IsBoundedAttach R (a i))
    (k : B → ι × A → ℚ) : (contract2 s t (Compatibility.matrixBlock a') k).ex F G ≤
      (contract2 s t (Compatibility.matrixBlock a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((kernel_pair_mono (Compatibility.Reaches.refl2 t) ((Compatibility.matrix_block_mono2 h).trans
      (Compatibility.attach_matrixBlock a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).ex_le F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (WeightedTensor.ex_nonneg ..) (Real.exp_pos _).le
  refine ex_attach_le hG t (Compatibility.matrixBlock a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt Compatibility.matrix_block_tensor_zero_of_tag_ne hx)
  · refine (halfPerimeter_le_of_near (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem ex_le_of_refines {s G : ℝ} (hG : 0 < G) {b b' : κ → Compatibility A} {a a' : ι → Compatibility A} (hb : ∀ k,
    (b' k).IsAttachRefinement (b k))
    (ha : ∀ i, (a' i).IsAttachRefinement (a i)) (m : Matrix κ ι ℚ) : (matrixPair s b' a' m).ex F G ≤ (matrixPair s b a m).ex F G := by
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up]
  refine mul_le_mul_of_nonneg_left ((ex_le_of_attachRefinement hG _ _ _ (Compatibility.matrixBlock2 ha)).trans ?_) (Real.exp_pos _).le
  rw [kernel_pair_ex_swap, kernel_pair_ex_swap F G s (Compatibility.matrixBlock b)]
  exact ex_le_of_attachRefinement hG _ _ _ (Compatibility.matrixBlock2 hb)

theorem ex_le_of_bounded {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → Compatibility A} {a a' : ι → Compatibility A}
    (hb : ∀ k, (b' k).IsBoundedAttach R (b k)) (ha : ∀ i, (a' i).IsBoundedAttach R (a i)) (m : Matrix κ ι ℚ) :
    (matrixPair s b' a' m).ex F G ≤ (matrixPair s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up, mul_assoc, add_comm (Real.log _),
      mul_add, add_div, Real.exp_add,
    ← mul_assoc (WeightedTensor.ex ..)]
  refine mul_le_mul_of_nonneg_left ((ex_matrixBlock_bounded_le hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [kernel_pair_ex_swap, kernel_pair_ex_swap F G s (Compatibility.matrixBlock b)]
  exact ex_matrixBlock_bounded_le hG _ hR hb _

variable {I : Finset BinaryIndex} {j : ℕ} {x : PartitionPath BinaryIndex} {E E' : Finset ℝ}

private def breakpointPoint (x : PartitionPath BinaryIndex) (E : Finset ℝ) (ω : CMFieldProperties2 I j) : ∀ l,
    (breakpointConfig I j x E).X l :=
  Option.rec ω fun e => ω.component2 (x e)

private theorem breakpointConfig_delta (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    (breakpointConfig I j x E).HasPointExpansion (fun ω (_ : Unit) => breakpointPoint x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (ite_eq_rat_indicator_mul 1).trans (congrArg (ratIndicator · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem breakpointConfig_weight (z) : (breakpointConfig I j x E).UpperStack z = -scaledPathLogCount x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem breakpointConfig_mono (h : E ⊆ E') : (breakpointConfig I j x E).Reaches (breakpointConfig I j x E') := by
  refine ((breakpointConfig_delta x E).compare_of_coordinate_dependence (breakpointConfig_delta x E') ?_ fun _ _ =>
      ((breakpointConfig_weight _).trans (breakpointConfig_weight _).symm).le).commutant_bound_of_pow_sub ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem eq_top_of_breakpoints_lt (hx : x.IsAdapted2) (hE : IsBreakpointSet x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem exists_bounded_refinement (hx : x.IsAdapted2) (hE : IsBreakpointSet x E) (hRenamed : ∀ e ∈ E',
    0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * dyadicScale j ≤ R) :
    ∃ e, (breakpointConfig I j x E').IsBoundedAttach R e ∧ e.IsAttachRefinement (breakpointConfig I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let component2 (t : Q) (ω : CMFieldProperties2 I j) : ClassWord I j := ω.component2 (x t.1)
  let q (t : E') : EuclideanPlane := !₂[t * dyadicScale j, 0]
  refine ⟨(breakpointConfig I j x E).attach2 (fun _ => ClassWord I j) component2 fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, component2, _, Compatibility.Reaches.refl2 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * dyadicScale j := mul_nonneg (hRenamed t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((breakpointConfig_delta x E').compare_of_coordinate_dependence (((breakpointConfig_delta x
      E).point_expansion_of_attach _ _).point_expansion_of_attach _ q) ?_ fun _ _ =>
      le_of_eq ?_).commutant_bound_of_pow_sub ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.component2 (x t) = ω'.component2 (x t)
        rw [eq_top_of_breakpoints_lt hx hE (hRenamed t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [Compatibility.upperStack_extendAssignment, Compatibility.upperStack_extendAssignment, breakpointConfig_weight,
        breakpointConfig_weight]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, hMinimal⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := hRenamed t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => hMinimal u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (CMFieldProperties2.component2 (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * dyadicScale j, 0] : EuclideanPlane) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((ite_eq_rat_indicator_mul 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (CMFieldProperties2.component2 (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.component2 hxe.symm)

end AuxiliaryTheory.PlanarValuation
