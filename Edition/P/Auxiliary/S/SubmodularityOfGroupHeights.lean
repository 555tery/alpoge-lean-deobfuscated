/- Reading edition
Proves diminishing increments along nested chains and submodularity of the group height of
point families, and bounds twice the height of three points by their perimeter.
-/

module

public import P.Auxiliary.T.TensorDegenerationAndColorConstraints
public import P.Auxiliary.T.TensorRestrictionAndMixtureExtension
import P.Auxiliary.P.PartialDiagonalSumValuationBounds
import P.Auxiliary.T.TriangleTensorMinimumWeightSlice

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem chain_of_normal {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mkLabeled (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (ImportedChain.val_partial_sum_lower_bound F T y hS h).trans
    (F.upper_companion (RatRestricts.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩

private theorem chain_increment_antitone (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    ImportedChain.restrictedGrade F y (insert q A) - ImportedChain.restrictedGrade F y A ≤
        ImportedChain.restrictedGrade F y (insert q S) - ImportedChain.restrictedGrade F y S := by
  have hc : ∀ z : V → Bool, diagonalIndicator A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v hWitness => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA hWitness)))
  have h1 := F.val_colorConstraint_le (diagonalIndicator (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.upper_companion (S := diagonalIndicator (A := Bool) (insert q A)) (RatRestricts.sub' (fun _ a =>
      (a, a)) fun z => by
    simp only [diagonalIndicator, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v hWitness => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem hWitness)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v hWitness => (hq u hu).trans (hq v hWitness).symm) y) h1
  rw [F.val_uniform, F.val_uniform] at h2
  have hLogBound28 : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ hLogBound28
  unfold ImportedChain.restrictedGrade
  linarith

theorem g_submodular (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, ImportedChain.restrictedGrade F y (B ∪ S) - ImportedChain.restrictedGrade F y S ≤
      ImportedChain.restrictedGrade F y (B ∪ S ∩ T) - ImportedChain.restrictedGrade F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.chain_increment_antitone y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold ImportedChain.restrictedGrade at hT
  linarith

theorem two_g_triangle_le_perimeter (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  have hper : 0 ≤ F.d a b + F.d b c + F.d c a :=
    add_nonneg (add_nonneg (F.d_nonneg ..) (F.d_nonneg ..)) (F.d_nonneg ..)
  refine ImportedChain.le_of_nat_mul_le_add_const2 (c := F.d a b + F.d b c + F.d c a) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ (F.d a b + F.d b c + F.d c a) * Real.log (2 * k + 1) :=
    ImportedChain.three_label_log_bound F ![a, b, c] k
  have hLogBound28 : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left hLogBound28 hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end TensorValuation

end AuxiliaryTheory
