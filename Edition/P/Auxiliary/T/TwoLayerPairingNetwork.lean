/- Reading edition
Splits coordinates of 𝔽2 vectors into two halves, defines two-layer shifted names and
target nodes, and characterizes when routed two-layer data matches pairings with opposite
labels.
-/

module

public import P.Auxiliary.P.PairConsistencyGadgetSizes

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairingNetwork
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

structure GeometricPoint2 (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_half_split {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (GeometricPoint2 T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev NodeSpace (T η : ℕ) := BinaryVector T × BinaryVector η
abbrev PureShimura2 (T η : ℕ) := BinaryVector T × F × BinaryVector η
def centeredMatrixOfCode {η : ℕ} (n : F × BinaryVector η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma centered_matrix_of_code_injective {η : ℕ} : Function.Injective (centeredMatrixOfCode (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma add_add_self {T : ℕ} (a b : BinaryVector T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace GeometricPoint2
variable {T η : ℕ} {CodeBit : Type} (G : GeometricPoint2 T η)

def embedSide (s : Bool) (d : BinaryVector η) : BinaryVector T := fun t => if G.H t = s then d (G.φ t) else 0
def extractSide (s : Bool) (g : BinaryVector T) : BinaryVector η := activeFiberValue (G.H · = s) G.φ g
def shiftedName (s : Bool) (m : NodeSpace T η → BinaryVector η) (i : NodeSpace T η) : BinaryVector η := m i + G.extractSide s i.1
def mid (m : NodeSpace T η → BinaryVector η) (i : NodeSpace T η) : BinaryVector T := i.1 + G.embedSide false (G.shiftedName false m i)
def stagePosition (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool) (i : NodeSpace T η) : BinaryVector T :=
    cond s (G.mid (m false) i) i.1
def targetNode (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool) (i : NodeSpace T η) : BinaryVector T :=
    G.stagePosition m s i + G.embedSide s (G.shiftedName s (m s) i)
def boxCoord (c : NodeSpace T η → Bool ⊕ CodeBit → F) (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool)
    (i : NodeSpace T η) : PureShimura2 T η :=
  (G.stagePosition m s i, pairLabel c i, G.shiftedName s (m s) i)
def boxRowCode2 (c : NodeSpace T η → Bool ⊕ CodeBit → F) (m : Bool → NodeSpace T η → BinaryVector η) (s :
    Bool) : PureShimura2 T η → Option (Bool × Fin η) → F :=
  activeFiberValue (GroupAction2 c) (G.boxCoord c m s) fun i =>
    optionValOrOne (selectNameOrWord (cond s (G.shiftedName false (m false) i) i.2) (lead c (G.shiftedName true (m true)) i))
def evalShifted {V : Type} (s : Bool) (u : PureShimura2 T η → V) (g : BinaryVector T) (n : F × BinaryVector η) : V :=
    u (g + G.embedSide s n.2, n)

variable {G} {c : NodeSpace T η → Bool ⊕ CodeBit → F} {m : Bool → NodeSpace T η → BinaryVector η}

lemma coordinate_submodule_apply {s : Bool} {t : Fin T} (h : G.H t = s) (g : BinaryVector T) : G.extractSide s g (G.φ t) = g t :=
  scatter_apply (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma coordinate_submodule_congr {s : Bool} {g g' : BinaryVector T} (h : ∀ t, G.H t = s → g t = g' t) :
    G.extractSide s g = G.extractSide s g' := by
  funext r
  unfold extractSide activeFiberValue
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma mid_apply (m : NodeSpace T η → BinaryVector η) (i : NodeSpace T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, embedSide, shiftedName, Pi.add_apply]
  split_ifs with h
  · rw [coordinate_submodule_apply h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma target_node_true_apply (i : NodeSpace T η) (t : Fin T) : G.targetNode m true i t = m (G.H t) i (G.φ t) := by
  simp only [targetNode, stagePosition, Bool.cond_true, Pi.add_apply, mid_apply, embedSide, shiftedName]
  cases h : G.H t
  · simp
  · simp [coordinate_submodule_apply h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma eval_shifted_target {V : Type} (s : Bool) (u : PureShimura2 T η → V) (i : NodeSpace T η) :
    G.evalShifted s u (G.targetNode m s i) (pairLabel c i, G.shiftedName s (m s) i) = u (G.boxCoord c m s i) := by
  rw [evalShifted, targetNode, add_add_self, boxCoord]
lemma layer_coord_eq_iff (s : Bool) (i : NodeSpace T η) (g : BinaryVector T) (n : F × BinaryVector η) :
    G.boxCoord c m s i = (g + G.embedSide s n.2, n) ↔
    G.targetNode m s i = g ∧ (pairLabel c i, G.shiftedName s (m s) i) = n := by
  rw [boxCoord, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [targetNode, e, add_add_self], by rintro rfl; rw [targetNode, add_add_self]⟩

lemma mid_names_distinct {m : NodeSpace T η → BinaryVector η} (h : EncodesPermutation c Prod.fst m) :
    EncodesPermutation c (G.mid m) (G.shiftedName false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [shiftedName, shiftedName, e, add_left_inj] at d
  exact h i j a b e r d

structure withinBounds (G : GeometricPoint2 T η) (c : NodeSpace T η → Bool ⊕ CodeBit → F) (m : Bool →
    NodeSpace T η → BinaryVector η) : Prop where
  mapInvariant : ∀ s i, GroupAction2 c i → m s (partner c i) = m s i
  names : ∀ s, EncodesPermutation c (G.stagePosition m s) (m s)

lemma withinBounds.eq_of_active_box_coord_eq2 (h : G.withinBounds c m) (s : Bool) (i j : NodeSpace T η) (a :
    GroupAction2 c i) (b : GroupAction2 c j)
    (e : G.boxCoord c m s i = G.boxCoord c m s j) : i = j := by
  simp only [boxCoord, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.extractSide s i.1 = G.extractSide s j.1 := coordinate_submodule_congr fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [stagePosition, mid_apply, ht] using this
  simpa only [shiftedName, this, add_left_inj] using e.2.2

lemma two_layer_pairing_iff {V : Type} [Zero V] (h : hasOppositePairs c) (ok : G.withinBounds c m) (v : NodeSpace T η →
    V) (u : Bool → PureShimura2 T η → V) :
    ((∀ s p, G.boxRowCode2 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, TaggedPairing (fun n => Sum.elim (fun n : F × BinaryVector η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.boxRowCode2 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (0, fun t => G.boxRowCode2 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, TaggedPairing (fun n => Sum.elim (fun n => G.evalShifted false (G.boxRowCode2 c m false) g n none)
          (fun n => G.boxRowCode2 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (n.1, fun t => G.boxRowCode2 c m true (g, n) (some (false, t))))
        (Sum.elim (G.evalShifted false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, TaggedPairing (fun n : (F × BinaryVector η) ⊕ F × BinaryVector η =>
          Sum.elim (fun _ => 0) (fun n => G.evalShifted true (G.boxRowCode2 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (0, fun t =>
            G.evalShifted true (G.boxRowCode2 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.evalShifted true (u true) g))) ↔
    (∀ s, u s = activeFiberValue (GroupAction2 c) (G.boxCoord c m s) v) ∧ ∀ i, GroupAction2 c i → v i = v (partner c i) := by
  have fl : ∀ s p, G.boxRowCode2 c m s p none = 1 ↔ ∃ i, GroupAction2 c i ∧ G.boxCoord c m s i = p :=
    fun s => scatter_flag_eq_one_iff (r := none) fun _ => rfl
  have fr : ∀ s g n, G.evalShifted s (G.boxRowCode2 c m s) g n none = 1 ↔
      ∃ i, GroupAction2 c i ∧ G.targetNode m s i = g ∧ (pairLabel c i, G.shiftedName s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [layer_coord_eq_iff])
  have fs : ∀ s g n, G.boxRowCode2 c m s (g, n) none = 1 ↔ ∃ i, GroupAction2 c i ∧ G.stagePosition m s i = g ∧
      (pairLabel c i, G.shiftedName s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [boxCoord, Prod.mk.injEq])
  have hStep : ∀ s i, GroupAction2 c i → G.boxRowCode2 c m s (G.boxCoord c m s i) = _ := fun s i a =>
      scatter_apply (ok.eq_of_active_box_coord_eq2 s) a
  have nm : ∀ s i j, GroupAction2 c i → GroupAction2 c j → G.targetNode m s i = G.targetNode m s j →
      (pairLabel c i, G.shiftedName s (m s) i) = (pairLabel c j, G.shiftedName s (m s) j) → i = j := fun s i j a b e e' =>
    ok.eq_of_active_box_coord_eq2 s i j a b (((layer_coord_eq_iff s i _ _).2 ⟨e,
        e'⟩).trans ((layer_coord_eq_iff s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [leader_pairing_iff h (G.targetNode m true) (G.shiftedName true (m true)) (fun i => centeredMatrixOfCode (0,
      G.shiftedName true (m true) i)) (fr true),
    two_sided_pairing_iff (ac := GroupAction2 c) (G.targetNode m false) (fun i => (pairLabel c i, G.shiftedName false (m false) i))
      (fun i => (pairLabel c i, G.shiftedName true (m true) i)) (fr false) (fs true),
    two_sided_pairing_iff (ac := GroupAction2 c) Prod.fst (fun i => (0, i.2)) (fun i => (pairLabel c i,
        G.shiftedName false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, eval_shifted_target, eq_scatter_iff (ok.eq_of_active_box_coord_eq2 _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, hz⟩
      have k : ∀ i, GroupAction2 c i → u true (G.boxCoord c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((hz i a).trans (k _ (active_partner h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (active_partner h a)).symm)⟩
  · exact fun i a => congrArg (fun w => centeredMatrixOfCode (0, w)) (funext fun t => congrFun (hStep false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (centered_matrix_of_code_injective e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => centeredMatrixOfCode (pairLabel c i, w)) (funext fun t =>
      congrFun (hStep true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (centered_matrix_of_code_injective e')
  · exact fun i a => funext fun t => by rw [target_node_true_apply, target_node_true_apply, ok.mapInvariant _ i a]
  · intro i a
    rw [eval_shifted_target, hStep true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (centered_matrix_of_code_injective d)).2)

end GeometricPoint2

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
