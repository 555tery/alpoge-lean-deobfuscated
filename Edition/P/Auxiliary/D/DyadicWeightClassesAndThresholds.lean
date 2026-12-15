/- Reading edition
Defines dyadic weight classes via thresholds 2ᵏa+1, shows every bounded weight lies in
some class, counts heavy classes, and bounds circuit sizes of threshold and class
indicators.
-/

module

public import P.Auxiliary.S.SmallCircuitsForArithmeticChecks

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.WeightClassCompression
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

def dyadicThreshold (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def InThresholdInterval (a κ n : ℕ) : Prop := dyadicThreshold a κ ≤ n ∧ n < dyadicThreshold a (κ + 1)

variable {a j k n κ w : ℕ}

lemma InThresholdInterval.le (h : InThresholdInterval a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma exists_weightClass (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), InThresholdInterval a κ n := by
  have ex : ∃ κ, n < dyadicThreshold a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show dyadicThreshold a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma classThreshold_lt_pow (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : dyadicThreshold a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma wt_eq_sum_fiber_weights (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma weightClass_count_bound {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (indicator2 (InThresholdInterval a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (indicator2 (InThresholdInterval a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (indicator2 (InThresholdInterval a (κ + 1) (wt fun i => S (p.1, p.2,
      i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [wt_eq_sum_fiber_weights S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (indicator_eq_one_iff.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma auxSpace_threshold_indicator {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, DependsOnOneCoord (act · i))
    (ho : DependsOnOneCoord o)
    (hIndexJ : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    hasSizeBound (20 * (card J + 1) * (w + 1)) fun x => indicator2 (o x = indicator2 (wt (act x) < n)) := by
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have hc : ∀ (p : J → Prop) t, binaryEncode (binaryDecode (w + 1) (height_bound_of_offdiag p t)) =
      height_bound_of_offdiag p t := fun p t =>
    binaryEncode_binaryDecode ((card_le_univ _).trans_lt hIndexJ)
  have hw : ∀ x, wt (act x) = height_bound_of_offdiag (act x · = 1) (card J) := fun x => by rw [prefixCount_card, wt]; congr
  refine of_size_le (elim_unique_witness (indicator_and (prefix_count_circuit (fun j => (ha j).reindex2 Sum.inl) fun t k => v (t, k))
    (SignedSumProduct.Carry2.binary_lt_with_carry (w + 1) (fun k => v (.last _, k)) (fun k =>
        DependsOnOneCoord.const (binaryDecode (w + 1) n k))
      (DependsOnOneCoord.const 0) (ho.reindex2 Sum.inl))) (fun x p => binaryDecode (w + 1) (height_bound_of_offdiag
          (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, binaryEncode_binaryDecode hn, eq_indicator_iff_one_iff, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (binaryEncode_injective ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma auxSpace_weightClass_indicator {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i,
    DependsOnOneCoord (act · i)) (ho : DependsOnOneCoord o)
    (hIndexJ : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    hasSizeBound (50 * (card J + 1) * (j + k + 2)) fun x => indicator2 (o x = indicator2 (InThresholdInterval a κ (wt (act x)))) := by
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le hIndexJ) (classThreshold_lt_pow (κ := j + 1) le_rfl hk)
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and
    (auxSpace_threshold_indicator (fun i => (ha i).reindex2 Sum.inl) (v false) hJ' (classThreshold_lt_pow (κ := κ) (by omega) hk))
    (auxSpace_threshold_indicator (fun i => (ha i).reindex2 Sum.inl) (v true) hJ' (classThreshold_lt_pow (κ := κ + 1) (by omega) hk)))
    (atom_relation (ho.reindex2 Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => indicator2 (wt (act x) < dyadicThreshold a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, eq_indicator_iff_one_iff, ne_eq, indicator_eq_one_iff, indicator_eq_one_iff, not_lt, InThresholdInterval]

end

end
end AuxiliaryTheory.SignedSumProduct.WeightClassCompression
