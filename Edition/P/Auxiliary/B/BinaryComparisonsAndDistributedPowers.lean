/- Reading edition
Bounds the auxiliary space for binary comparisons and capped powers, then sums shifted
integer quotients to construct a translation invariant power of two.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.AdjointCharts2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma auxiliary_space_binary_lt [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (c : ℕ) :
    hasSizeBound (5 * w + 1) fun x => indicator2 (binaryEncode (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · refine congr_fun2 (SignedSumProduct.Carry2.binary_lt_with_carry w ha (fun i =>
      DependsOnOneCoord.const (binaryDecode w c i)) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 1)) fun x => ?_
    simp [binaryEncode_binaryDecode hc]
  · exact congr_fun2 representable_one fun x => bool_indicator_of_true ((binaryEncode_lt_two_pow _).trans_le (not_lt.1 hc))

lemma auxiliary_space_le_binary [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (c : ℕ) :
    hasSizeBound (5 * w + 1) fun x => indicator2 (c ≤ binaryEncode (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine congr_fun2 (SignedSumProduct.Carry2.binary_lt_with_carry w ha (fun i =>
      DependsOnOneCoord.const (binaryDecode w c i)) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0)) fun x => ?_
    simp [binaryEncode_binaryDecode hc]
  · refine congr_fun2 (of_size_le (atom_relation (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0)
      (DependsOnOneCoord.const 0) fun _ _ _ => False) (by omega))
      fun x => bool_indicator_congr (iff_false_intro fun h => hc (h.trans_lt (binaryEncode_lt_two_pow _)))

lemma auxiliary_space_binary_interval [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (h off H : ℕ) :
    hasSizeBound (10 * w + 2) fun x => indicator2 (off < h + binaryEncode (a x) ∧ h + binaryEncode (a x) ≤ H + off) :=
  (indicator_and (auxiliary_space_le_binary ha (off + 1 - h)) (auxiliary_space_binary_lt ha (H + off + 1 - h))).mono (by omega)
    fun x => bool_indicator_congr (by omega)

omit [Val] in
lemma sum_supported_bits_eq_pow_min (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (indicator2 (indicator2 (k.1 < m) =
    (0 : F) → z k = 0) : LaurentPoly) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (indicator2 (indicator2 (k < m) = (0 : F) → y = 0) : LaurentPoly) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_prod_pi fun (k : Fin n) (y : F) => (indicator2 (indicator2 (k.1 < m) = (0 : F) → y = 0) : LaurentPoly)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : LaurentPoly) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma auxiliary_space_pow_min_binary [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (n : ℕ) :
    hasSizeBound (1003 * (n + w + 1)) fun x => 2 ^ min n (binaryEncode (a x)) := by
  have auxiliary_binary_prefix := unary_threshold_circuit (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).reindex2 Sum.inl)
    fun _ => DependsOnOneCoord.coord3 _
  have free := sum_aux_vars (ι := ι ⊕ Fin n) (B := Fin n) (prod_uniform fun k : Fin n =>
    atom_relation (DependsOnOneCoord.coord3 (.inl (.inr k))) (DependsOnOneCoord.coord3 (.inr k))
        (DependsOnOneCoord.coord3 (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (sum_aux_vars (auxiliary_binary_prefix.mul free)).mono (by simp; omega) fun x => ?_
  rw [← sum_supported_bits_eq_pow_min, ← sum_indicator_eq_mul_right (fun k : Fin n => (indicator2 (k.1 < binaryEncode (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (indicator2 (o k = 0 → z k = 0) : LaurentPoly)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (bool_indicator_congr funext_iff.symm)

omit [Val] in
lemma binary_encode_high_bits (z : Fin (T + w) → F) : binaryEncode (fun k => z (Fin.natAdd T k)) = binaryEncode z / 2 ^ T := by
  have e : binaryEncode z = binaryEncode (fun k => z (Fin.castAdd w k)) + 2 ^ T * binaryEncode fun k => z (Fin.natAdd T k) := by
    simp only [binaryEncode_eq_sum, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (binaryEncode_lt_two_pow _), zero_add]

lemma exists_shifted_quotient_power [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i,
    DependsOnOneCoord (a · i))
    (hd : ∀ i, DependsOnOneCoord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → LaurentPoly, hasSizeBound (1100 * (n + T + w + 1)) f ∧
      ∀ x, binaryEncode (a x) ≤ off → f x = 2 ^ min n ((off - binaryEncode (a x) + binaryEncode (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ B → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have hDecodeBound := binary_add_circuit (T + w) (ι := ι ⊕ B) (a := fun _ => binaryDecode (T + w) off)
    (b := fun x => tensorPow_regroup (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => DependsOnOneCoord.const _) (dependsOnOneCoord_padTo fun i => (hd i).reindex2 Sum.inl) (fun _ =>
        v _) (DependsOnOneCoord.const 0)
  have hRightInputBound := binary_add_circuit (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => tensorPow_regroup (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (dependsOnOneCoord_padTo fun i => (ha i).reindex2 Sum.inl) (fun _ => v _) (DependsOnOneCoord.const 0)
  have pow := auxiliary_space_pow_min_binary (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, of_size_le (sum_aux_vars ((indicator_and hDecodeBound hRightInputBound).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have hOffsetEncodeLt : off + binaryEncode (ad x) < 2 ^ (T + w) := by
    have := binaryEncode_lt_two_pow (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => binaryDecode (T + w) (cond t.1 (off - binaryEncode (a x) + binaryEncode (ad x))
      (off + binaryEncode (ad x))) t.2
  have h0 : binaryEncode (fun k => b₀ (false, k)) = off + binaryEncode (ad x) := binaryEncode_binaryDecode hOffsetEncodeLt
  have h1 : binaryEncode (fun k => b₀ (true, k)) = off - binaryEncode (a x) + binaryEncode (ad x) :=
    binaryEncode_binaryDecode (k := off - binaryEncode (a x) + binaryEncode (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, binaryEncode_padTo (Nat.le_add_right T w), binaryEncode_padTo (Nat.le_add_left w T),
    binaryEncode_binaryDecode (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← binary_encode_high_bits, ← sum_indicator_eq_mul_right b₀ fun b =>
      (2 : LaurentPoly) ^ min n (binaryEncode fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (bool_indicator_congr ?_)
  change binaryEncode (fun k => b (false, k)) = off + binaryEncode (ad x) ∧
    binaryEncode (fun k => b (false, k)) = binaryEncode (fun k => b (true, k)) + binaryEncode (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (eq_binaryDecode_of_encode_eq h.1) k
    · exact congrFun (eq_binaryDecode_of_encode_eq (show binaryEncode (fun k => b (true, k)) =
        off - binaryEncode (a x) + binaryEncode (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma sum_shifted_div_eq {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma sum_capped_binary_div_eq {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BinaryVector T, min n ((q + binaryEncode g) / 2 ^ T) = q := by
  have h : ∀ g : BinaryVector T, min n ((q + binaryEncode g) / 2 ^ T) = (q + binaryEncode g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := binaryEncode_lt_two_pow g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (sum_shifted_div_eq (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma exists_invariant_difference_power [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T →
    F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (hd : ∀ i, DependsOnOneCoord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, binaryEncode (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := exists_shifted_quotient_power ha hd n hoff
  refine ⟨_, local_rules.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [sum_capped_binary_div_eq (by omega)]

end
end AuxiliaryTheory.SignedSumProduct.AdjointCharts2
