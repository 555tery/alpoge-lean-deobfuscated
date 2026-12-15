/- Reading edition
Constructs a graded growth model from attached labels and edge diagonals, proves
nonvanishing, and combines their valuation contributions into a lower bound.
-/

module

public import P.Auxiliary.G.GradedFamilyActionValuationBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowth
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem val_le_of_coordinate_pullback (ψ : GradedValuation P B G) {S : StructuralData B Z' W' V X'} {T :
    StructuralData B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : StructuralData B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.RatRestricts U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [localApply_functional (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have hCompat : U.ForwardStep T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun hEq => hz (funext fun b => ?_)
      rw [← hEq b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y hCompat hU)

variable (D : PlanarGrowthData B)

abbrev GrowthLabelIndex : Type := {a : D.A // D.indexOf a = none} ⊕ D.J

def growthLabelNode : GrowthLabelIndex D → B := Sum.elim (fun a => D.node a) D.segmentNode

abbrev Orthogonal2 (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def growthLabelVertex : GrowthLabelIndex D → Orthogonal2 D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (ExtendedLabel Db : Type) (Dc : D.J → Type)

@[reducible] def growthModelFiber (X : V → Type) : Orthogonal2 D V → Type :=
  sumFamily (sumFamily X (sumFamily (fun _ => ExtendedLabel) (sumFamily Dc fun _ => Db))) fun j => ExtendedLabel × Dc j × Db

def extendGradedFamily (T : StructuralData B Z W V X) : StructuralData B (Z × ExtendedLabel) W (Orthogonal2 D V)
    (growthModelFiber D ExtendedLabel Db Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.indexOf a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.segmentNode j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def segmentEndpoints : D.J ⊕ D.J → Bool → Orthogonal2 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def growthVertexInclusion : V ⊕ GrowthLabelIndex D → Orthogonal2 D V := Sum.elim (fun v => .inl (.inl v)) (growthLabelVertex D)

variable [Fintype ExtendedLabel] [Nonempty ExtendedLabel] [Fintype Db] [Nonempty Db] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance instFintypeGrowthModelFiber (p : Orthogonal2 D V) : Fintype (growthModelFiber D ExtendedLabel Db Dc X p) :=
  inferInstanceAs (Fintype (sumFamily (sumFamily X (sumFamily (fun _ => ExtendedLabel) (sumFamily Dc fun _ =>
      Db))) (fun j => ExtendedLabel × Dc j × Db) p))

open Classical in
def labeledEdgeTensor (T : StructuralData B Z W V X) : StructuralData B ((Z × ExtendedLabel) × Unit) (W × Unit) (Orthogonal2 D V) fun _ =>
    (∀ p, sumFamily X (fun _ : GrowthLabelIndex D => ExtendedLabel) p) × ∀ e, sumFamily Dc (fun _ : D.J => Db) e :=
  ((T.attachLabels (growthLabelNode D) fun _ => (univ : Finset ExtendedLabel)).push (growthVertexInclusion D)).tensor2
    (StructuralData.trivialGrading B (edgeDiagonal (segmentEndpoints D) (sumFamily Dc fun _ => Db)))

def reindex_pullback : ∀ p : Orthogonal2 D V, (∀ p, sumFamily X (fun _ : GrowthLabelIndex D =>
    ExtendedLabel) p) × (∀ e, sumFamily Dc (fun _ : D.J => Db) e) →
    growthModelFiber D ExtendedLabel Db Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.indexOf a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary ExtendedLabel
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem labeled_edge_tensor_eq_pullback (T : StructuralData B Z W V X) (z w x) : labeledEdgeTensor D ExtendedLabel Db Dc T z w x =
    extendGradedFamily D ExtendedLabel Db Dc T (fun b => (z b).1) (fun b => (w b).1) fun p =>
        reindex_pullback D ExtendedLabel Db Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.indexOf a = none), reindex_pullback D ExtendedLabel Db Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (growthVertexInclusion D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [labeledEdgeTensor, StructuralData.tensor2, AuxiliaryTheory.tensor2, StructuralData.push,
      AuxiliaryTheory.push, StructuralData.attachLabels, StructuralData.trivialGrading, edgeDiagonal,
      extendGradedFamily, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem attach_labels_univ_ne_zero {A : Type} {T : StructuralData B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.attachLabels node (fun _ => (univ : Finset ExtendedLabel)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : ExtendedLabel := Classical.arbitrary ExtendedLabel
  let x' : ∀ p, sumFamily X (fun _ : A => ExtendedLabel) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [StructuralData.attachLabels, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem push_ne_zero2 {V' : Type} [Fintype V'] [DecidableEq V'] {T : StructuralData B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => push_ne_zero hw f (congrFun (congrFun h z) w)

theorem tensor_trivial_grading_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.tensor2 (StructuralData.trivialGrading B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => tensor_ne_zero hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem growth_edge_fiber_nonempty : ∀ e, Nonempty (sumFamily Dc (fun _ : D.J => Db) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty Db)

open Classical in
theorem growth_edge_diagonal_ne_zero : edgeDiagonal (segmentEndpoints D (V := V)) (sumFamily Dc fun _ => Db) ≠ 0 := fun h => by
  have := growth_edge_fiber_nonempty D Db Dc
  simpa [edgeDiagonal] using congrFun h fun _ _ => Classical.arbitrary _

theorem labeled_edge_tensor_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) : labeledEdgeTensor D ExtendedLabel Db Dc T ≠ 0 := by
  classical
  exact tensor_trivial_grading_ne_zero (push_ne_zero2 (attach_labels_univ_ne_zero ExtendedLabel h0 _) _)
      (growth_edge_diagonal_ne_zero D Db Dc)

theorem growth_model_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) : extendGradedFamily D ExtendedLabel Db Dc T ≠ 0 := fun h =>
  labeled_edge_tensor_ne_zero D ExtendedLabel Db Dc h0 (by
    funext z w x
    rw [labeled_edge_tensor_eq_pullback, h]
    rfl)

theorem growth_model_val_lower_bound (hG : 0 < G) (ψ : GradedValuation P B G) {F : TensorValuation P} (hF :
    ψ.ExtendsTensorValuation F id id) {T : StructuralData B Z W V X}
    (h0 : T ≠ 0) (π : Orthogonal2 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // growthLabelNode D h = b} => π (growthLabelVertex D h)) * Real.log (Fintype.card ExtendedLabel) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card Db)) ≤
      ψ.val (extendGradedFamily D ExtendedLabel Db Dc T) π := by
  classical
  have := growth_edge_fiber_nonempty D Db Dc
  refine le_trans (le_of_eq ?_) (val_le_of_coordinate_pullback ψ (Equiv.prodUnique _ Unit) Prod.fst
      (reindex_pullback D ExtendedLabel Db Dc)
    (labeled_edge_tensor_eq_pullback D ExtendedLabel Db Dc T) (labeled_edge_tensor_ne_zero D ExtendedLabel Db Dc h0) π)
  have hw : StructuralData.trivialGrading B (edgeDiagonal (segmentEndpoints D (V := V)) (sumFamily Dc fun _ => Db)) ≠ 0 := fun h =>
    growth_edge_diagonal_ne_zero D Db Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ growthVertexInclusion D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (growthLabelVertex D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (edgeDiagonal (segmentEndpoints D (V := V)) (sumFamily Dc fun _ => Db)) π
  rw [Function.id_comp, F.edgeDiagonal, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [labeledEdgeTensor, ψ.mul π (push_ne_zero2 (attach_labels_univ_ne_zero ExtendedLabel h0 _) _) hw,
      ψ.push _ _ (attach_labels_univ_ne_zero ExtendedLabel h0 _), hπ,
    ψ.val_attach_eq_add_sum hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end AuxiliaryTheory.PlanarValuation.PlanarGrowth
