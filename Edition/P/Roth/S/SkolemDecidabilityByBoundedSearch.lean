/- Reading edition
Constructs a computable search for zero terms of integer recurrences and derives Skolem
decidability from computable evaluation and a computable search bound.
-/

module
public import P.Roth.S.SkolemProblemSpecifications
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

open Encodable

private theorem natAbs_eq_encode_succ_div_two (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem primrec_natAbs2 {α : Type} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (natAbs_eq_encode_succ_div_two (f a)).symm

private def recurrenceInputHeight (p : List ℤ × List ℤ) : ℕ :=
  ((p.1 ++ p.2).map Int.natAbs).foldr max 0

private theorem primrec_recurrence_input_height : Primrec recurrenceInputHeight :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (primrec_natAbs2 Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private theorem nat_abs_le_fold_max_of_mem {l : List ℤ} {z : ℤ} (hz : z ∈ l) :
    z.natAbs ≤ (l.map Int.natAbs).foldr max 0 := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hz)

private theorem abs_le_input_height_of_mem {p : List ℤ × List ℤ} {z : ℤ} (hz : z ∈ p.1 ++ p.2) :
    |z| ≤ (recurrenceInputHeight p : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast nat_abs_le_fold_max_of_mem hz

private theorem abs_coeff_le_input_height (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (recurrenceInputHeight p : ℤ) :=
  abs_le_input_height_of_mem (List.mem_append_left _ (List.get_mem _ _))

private theorem abs_initial_le_input_height (p : List ℤ × List ℤ) (i : ℕ) :
    |p.2.getD i 0| ≤ (recurrenceInputHeight p : ℤ) := by
  by_cases hi : i < p.2.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact abs_le_input_height_of_mem (List.mem_append_right _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega), abs_zero]
    exact Int.natCast_nonneg _

private def hasZeroThrough (p : List ℤ × List ℤ) : ℕ → Bool
  | 0 => decide (paddedSkolemSequence p.1 p.2 0 = 0)
  | n + 1 => hasZeroThrough p n || decide (paddedSkolemSequence p.1 p.2 (n + 1) = 0)

private theorem has_zero_through_iff (p : List ℤ × List ℤ) (n : ℕ) :
    hasZeroThrough p n = true ↔ ∃ k ≤ n, paddedSkolemSequence p.1 p.2 k = 0 := by
  induction n with
  | zero =>
    rw [hasZeroThrough, decide_eq_true_iff]
    exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => by rwa [Nat.le_zero.1 hk] at h⟩
  | succ n ih =>
    rw [hasZeroThrough, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n + 1, le_rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inr h

private theorem computable_decide_int_eq_zero {α : Type} [Primcodable α] {f : α → ℤ}
    (hf : Computable f) : Computable fun a => decide (f a = 0) :=
  ((Primrec.eq.decide : Primrec₂ fun a b : ℤ => decide (a = b)).to_comp.comp hf
    (Computable.const 0)).of_eq fun _ => decide_eq_decide.2 Iff.rfl

private theorem computable_has_zero_through (hu : RecSeqListComputableSpec) :
    Computable fun x : (List ℤ × List ℤ) × ℕ => hasZeroThrough x.1 x.2 := by
  have hu' : Computable fun q : (List ℤ × List ℤ) × ℕ => paddedSkolemSequence q.1.1 q.1.2 q.2 := hu
  have hd := computable_decide_int_eq_zero hu'
  have h0 : Computable fun x : (List ℤ × List ℤ) × ℕ => decide (paddedSkolemSequence x.1.1 x.1.2 0 = 0) :=
    (hd.comp (Computable.fst.pair (Computable.const 0))).of_eq fun _ => rfl
  have hz : Computable fun y : ((List ℤ × List ℤ) × ℕ) × (ℕ × Bool) =>
      decide (paddedSkolemSequence y.1.1.1 y.1.1.2 (y.2.1 + 1) = 0) :=
    (hd.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).of_eq fun _ => rfl
  have hs : Computable₂ fun (x : (List ℤ × List ℤ) × ℕ) (y : ℕ × Bool) =>
      (y.2 || decide (paddedSkolemSequence x.1.1 x.1.2 (y.1 + 1) = 0)) :=
    ((Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) hz).of_eq fun _ => rfl).to₂
  refine (Computable.nat_rec Computable.snd h0 hs).of_eq ?_
  rintro ⟨p, n⟩
  induction n with
  | zero => exact (hasZeroThrough.eq_1 p).symm
  | succ n ih =>
    rw [hasZeroThrough.eq_2, ← ih]

theorem skolem_decidable_of_computable_bound : SkolemDecidableOfBoundSpec := by
  intro hu B hB hbound
  unfold SkolemZeroExistenceDecidable
  rw [ComputablePred.computable_iff]
  have hComputable : Computable fun p : List ℤ × List ℤ => B p.1.length (recurrenceInputHeight p) :=
    (hB.comp (Computable.list_length.comp Computable.fst) primrec_recurrence_input_height.to_comp).of_eq
      fun _ => rfl
  refine ⟨fun p => hasZeroThrough p (B p.1.length (recurrenceInputHeight p)),
    ((computable_has_zero_through hu).comp (Computable.id.pair hComputable)).of_eq fun _ => rfl, ?_⟩
  funext p
  refine propext ⟨fun h => (has_zero_through_iff p _).2 ?_, fun h => ?_⟩
  · exact hbound p.1.length (recurrenceInputHeight p) (fun i => p.1.get i) (fun i => p.2.getD i 0)
      (abs_coeff_le_input_height p) (fun i => abs_initial_le_input_height p i) h
  · obtain ⟨k, -, hk⟩ := (has_zero_through_iff p _).1 h
    exact ⟨k, hk⟩

end ArithmeticCore.Roth2.Subspace2
