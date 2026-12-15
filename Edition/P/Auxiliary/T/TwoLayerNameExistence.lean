/- Reading edition
Counts node spaces, shows shifted and middle names depend on a single coordinate, and
constructs valid two-layer names whose routing indicator has polynomially bounded
auxiliary cost.
-/

module

public import P.Auxiliary.T.TwoLayerPairingNetwork
public import P.Auxiliary.P.PairConsistencyUnderReindexing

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

variable {T η : ℕ} {ι CodeBit Kv : Type}

lemma card_node_space : card (NodeSpace T η) = 2 ^ T * 2 ^ η := by simp
lemma card_labeled_node : card (PureShimura2 T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace GeometricPoint2
variable (G : GeometricPoint2 T η) {m : (ι → F) → NodeSpace T η → BinaryVector η}
lemma shifted_name_one_coord (hm : ∀ i t, DependsOnOneCoord (m · i t)) (s i t) : DependsOnOneCoord fun x => G.shiftedName s (m x) i t :=
  (hm i t).map (· + G.extractSide s i.1 t)
lemma mid_one_coord [Nonempty ι] (hm : ∀ i t, DependsOnOneCoord (m · i t)) (i t) : DependsOnOneCoord fun x => G.mid (m x) i t := by
  simp only [mid_apply]
  exact DependsOnOneCoord.dite2 (fun _ => hm i _) fun _ => .const _

def eq_zero_of_zsmul_eq_zero (col : (NodeSpace T η → BinaryVector T) → NodeSpace T η → BinaryVector η) (s :
    Bool) : NodeSpace T η → BinaryVector η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma exists_two_layer_names (hc : BucketColoringClaim) (CodeBit : Type) [Fintype CodeBit] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (NodeSpace T η → Bool ⊕ CodeBit → F) → Bool → NodeSpace T η → BinaryVector η, (∀ c, hasOppositePairs c →
        G.withinBounds c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → NodeSpace T η → Bool ⊕ CodeBit → F) (o : (ι → F) → Bool → PureShimura2 T η → Option (Bool × Fin η) → F),
      (∀ j t, DependsOnOneCoord (c · j t)) → (∀ s p t, DependsOnOneCoord (o · s p t)) →
      hasSizeBound (10 ^ 16 * (2 ^ T * 2 ^ η) * (card CodeBit + T) ^ 5) fun x => indicator2 (o x =
          G.boxRowCode2 (c x) (m (c x)) ∧ hasOppositePairs (c x)) := by
  have hPowLe : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_claim hc (NodeSpace T η) CodeBit (Fin T) (σ := 2 * T) (η :=
      η) (card_node_space.trans_le hPowLe) (by omega)
  have ok : ∀ c, hasOppositePairs c → G.withinBounds c (G.eq_zero_of_zsmul_eq_zero (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (mid_names_distinct n0)]
  refine ⟨fun c => G.eq_zero_of_zsmul_eq_zero (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × NodeSpace T η × Fin η
  have lb : ∀ b j t, DependsOnOneCoord fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .coord3 _
  have hDependsLeft : ∀ j t, DependsOnOneCoord fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).reindex2 Sum.inl
  let m : (ι ⊕ B → F) → Bool → NodeSpace T η → BinaryVector η := fun x s j t => x (.inr (some s, j, t))
  have hDependsAll : ∀ s j t, DependsOnOneCoord fun x => G.stagePosition (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.mid_one_coord (lb _) j t]
  have lp : ∀ (s : Bool) (j : NodeSpace T η) t, DependsOnOneCoord fun x => cond s (G.shiftedName false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.shifted_name_one_coord (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and
    (indicator_forall fun s : Bool => h1 _ _ (fun x => G.stagePosition (m x) s) (fun x =>
        m x s) hDependsLeft (hDependsAll s) (lb (some s)))
    (auxSpace_isLeadOutput_bound (b := 10 * (card CodeBit + T)) (component2 := fun x =>
        G.shiftedName true (m x true)) hDependsLeft (G.shifted_name_one_coord (lb _) _)
      (lb none) (card_node_space.le.trans (by omega)) hM (by simp; omega)))
    (indicator_forall fun s : Bool => auxSpace_isScatteredOutput_bound (b := 10 * (card CodeBit + T)) (ν :=
        fun x => G.boxCoord (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => selectNameOrWord (cond s (G.shiftedName false (m x false) i) i.2) fun t => x (.inr (none, i, t))) packNameTriple
      (fun j => hDependsLeft j (.inl true)) (fun j => dependsOnOneCoord_packNameTriple (hDependsAll s j)
          (hDependsLeft j _) (G.shifted_name_one_coord (lb _) s j))
      (fun j => dependsOnOneCoord_selectName (lp s j) (lb none j)) (fun p t => (lo s p t).reindex2 Sum.inl)
      ((congrArg₂ (· + ·) card_node_space card_labeled_node).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.shiftedName true (G.eq_zero_of_zsmul_eq_zero (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.eq_zero_of_zsmul_eq_zero (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, isLeadOutput_iff]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, hRest⟩
      have e : m (Sum.elim x b) = G.eq_zero_of_zsmul_eq_zero (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 hRest
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [boxRowCode2, ← e2] using (isScatteredOutput_iff packNameTriple_injective
          ((ok _ h).eq_of_active_box_coord_eq2 s)).1 (hRest s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (isScatteredOutput_iff packNameTriple_injective
          ((ok _ h).eq_of_active_box_coord_eq2 s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (NodeSpace T η), card_node_space, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card CodeBit + T + 2 * T + 1) ^ 5 ≤ (4 * (card CodeBit + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card CodeBit + T) ^ 3 ≤ (card CodeBit + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card CodeBit + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card CodeBit + T) ^ 5 = y, (card CodeBit + T) ^ 3 = z, (card CodeBit + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end GeometricPoint2

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
