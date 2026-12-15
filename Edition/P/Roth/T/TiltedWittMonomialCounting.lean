/- Reading edition
Projects fixed-weight Witt multi-indices away from one coordinate and compares weighted
simplex counts to derive a strict cardinality inequality under a tilted weight condition.
-/

module
public import P.Roth.A.AuxiliaryPolynomialDimensionCount
public import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def tailCoord : Fin n ⊕ Fin (n - 1) → CoordIndex (binaryDepth n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def baseCoord4 (hn : 1 ≤ n) : CoordIndex (binaryDepth n) := ⟨(1, 0), hn⟩

theorem tail_coord_injective : Function.Injective (tailCoord (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : CoordIndex (binaryDepth n) => v.1.2) h))
  · exact absurd (congrArg (fun v : CoordIndex (binaryDepth n) => v.1.1) h) (by simp [tailCoord])
  · exact absurd (congrArg (fun v : CoordIndex (binaryDepth n) => v.1.1) h) (by simp [tailCoord])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : CoordIndex (binaryDepth n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem tail_coord_ne_base_coord (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : tailCoord s ≠ baseCoord4 hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : CoordIndex (binaryDepth n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : CoordIndex (binaryDepth n) => v.1.2) h
    omega

theorem exists_tail_coord_of_ne_base (hn : 1 ≤ n) (v : CoordIndex (binaryDepth n)) (hWitness : v ≠ baseCoord4 hn) : ∃ s,
    tailCoord s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl hWitness
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_eq_base_add_sum_tail (hn : 1 ≤ n) (f : CoordIndex (binaryDepth n) → ℝ) :
    ∑ v, f v = f (baseCoord4 hn) + ∑ s, f (tailCoord s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (baseCoord4 hn))]
  congr 1
  have h : Finset.univ.erase (baseCoord4 hn) = Finset.univ.image tailCoord := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨exists_tail_coord_of_ne_base hn v, by rintro ⟨s, rfl⟩; exact tail_coord_ne_base_coord hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => tail_coord_injective hab]

theorem finsupp_weight_eq_sum_univ {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

theorem index_weight_eq_base_add_sum_tail (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : WittMultiIndex (binaryDepth n)) :
    indexWeight p ω a = a (baseCoord4 hn) * (ω 1 * coordWeight p (baseCoord4 hn)) +
      ∑ s, (a (tailCoord s) : ℝ) * (ω (tailCoord s).1.1 * coordWeight p (tailCoord s)) := by
  unfold indexWeight
  rw [finsupp_weight_eq_sum_univ, sum_eq_base_add_sum_tail hn]
  rfl

theorem firstSlotWeight_zero : firstSlotWeight 0 = 1 := by simp [firstSlotWeight]

theorem first_slot_weight_one : firstSlotWeight 1 = 0 := by simp [firstSlotWeight]

theorem coord_weight_base_coord (hn : 1 ≤ n) : coordWeight p (baseCoord4 hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def tiltedTailWeight (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * firstSlotWeight (tailCoord s).1.1) * coordWeight p (tailCoord s)

theorem tilted_tail_weight_pos {lam : ℝ} (hLamLowerBound : 0 ≤ lam) (s : Fin n ⊕ Fin (n - 1)) : 0 < tiltedTailWeight p n lam s := by
  have hx : 0 ≤ firstSlotWeight (tailCoord s).1.1 := by unfold firstSlotWeight; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (coord_weight_pos (p := p) _)

def tailIndex2 (a : WittMultiIndex (binaryDepth n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (tailCoord s)

theorem tail_index_apply (a : WittMultiIndex (binaryDepth n)) (s : Fin n ⊕ Fin (n - 1)) :
    tailIndex2 a s = a (tailCoord s) := rfl

theorem weight_tail_index_eq (hn : 1 ≤ n) (lam : ℝ) (a : WittMultiIndex (binaryDepth n)) :
    Finsupp.weight (tiltedTailWeight p n lam) (tailIndex2 a) =
      indexWeight p 1 a - a (baseCoord4 hn) * coordWeight p (baseCoord4 hn) + lam * indexWeight p firstSlotWeight a := by
  rw [finsupp_weight_eq_sum_univ, index_weight_eq_base_add_sum_tail hn 1 a, index_weight_eq_base_add_sum_tail hn firstSlotWeight a]
  simp only [tail_index_apply, tiltedTailWeight, Pi.one_apply, one_mul, first_slot_weight_one, zero_mul, mul_zero, zero_add]
  have h : ∀ s, (a (tailCoord s) : ℝ) * ((1 + lam * firstSlotWeight (tailCoord s).1.1) * coordWeight p (tailCoord s)) =
      a (tailCoord s) * coordWeight p (tailCoord s) +
        lam * (a (tailCoord s) * (firstSlotWeight (tailCoord s).1.1 * coordWeight p (tailCoord s))) := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem prod_tilted_tail_weight (lam : ℝ) :
    ∏ s, tiltedTailWeight p n lam s = (1 + lam) ^ n * ∏ s, coordWeight p (tailCoord (n := n) s) := by
  simp only [tiltedTailWeight, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [tailCoord, firstSlotWeight]

theorem card_binary_tail_indices (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_pow_succ_le_two_mul_pow2 {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_tilted_tail_weight_le (hn : 1 ≤ n) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) :
    ∑ s, tiltedTailWeight p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_pow_succ_le_two_mul_pow2 hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [sum_pow_succ_le_two_mul_pow2 hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, tiltedTailWeight p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [tiltedTailWeight, tailCoord, firstSlotWeight, coordWeight]
  have eB : ∑ j : Fin (n - 1), tiltedTailWeight p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [tiltedTailWeight, tailCoord, firstSlotWeight, coordWeight]
  rw [eA, eB]
  nlinarith


theorem eq_of_index_weight_eq_of_tail_eq (hn : 1 ≤ n) {a b : WittMultiIndex (binaryDepth n)} {γ : ℝ} (ha : indexWeight p 1 a = γ)
    (hb : indexWeight p 1 b = γ) (h : tailIndex2 a = tailIndex2 b) : a = b := by
  have hs : ∀ s, a (tailCoord s) = b (tailCoord s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases hWitness : v = baseCoord4 hn
  · subst hWitness
    have e1 := index_weight_eq_base_add_sum_tail (p := p) hn 1 a
    have e2 := index_weight_eq_base_add_sum_tail (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := coord_weight_pos (p := p) (baseCoord4 hn)
    have h' : (a (baseCoord4 hn) : ℝ) * coordWeight p (baseCoord4 hn) = b (baseCoord4 hn) * coordWeight p (baseCoord4 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := exists_tail_coord_of_ne_base hn v hWitness
    exact hs s

theorem restricted_indices_tilted_upper_bound (hn : 1 ≤ n) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) (e ν : ℕ) :
    ((restrictedWeightIndices p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, coordWeight p (tailCoord (n := n) s))) := by
  have hw := tilted_tail_weight_pos (p := p) (n := n) hLamLowerBound
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg hLamLowerBound (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 : (restrictedWeightIndices p n e ν).ncard ≤ {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight
      (tiltedTailWeight p n lam) b ≤ (e : ℝ) + lam * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn tailIndex2 ?_ ?_ (finite_weight_le_of_pos hw _)
    · rintro a ⟨hA7, haAux6⟩
      show _ ≤ _
      rw [weight_tail_index_eq hn, hA7]
      have h0 : 0 ≤ (a (baseCoord4 hn) : ℝ) * coordWeight p (baseCoord4 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (coord_weight_pos (p := p) _).le
      have h2 : lam * indexWeight p firstSlotWeight a ≤ lam * ν := mul_le_mul_of_nonneg_left haAux6.le hLamLowerBound
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact eq_of_index_weight_eq_of_tail_eq hn ha hb hab
  have h2 := extended_state_factor_count_le hw hT
  rw [card_binary_tail_indices hn, prod_tilted_tail_weight] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, tiltedTailWeight p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have hLamPos3 : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, coordWeight p (tailCoord (n := n) s) := Finset.prod_pos fun s _ => coord_weight_pos (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_tilted_tail_weight_le (p := p) hn hLamLowerBound]) _

def completeIndex (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : WittMultiIndex (binaryDepth n) :=
  Finsupp.single (baseCoord4 hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (tailCoord s).1.2) + Finsupp.mapDomain tailCoord b

theorem complete_index_tail_coord (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : completeIndex p hn e b (tailCoord s) = b s := by
  rw [completeIndex, Finsupp.add_apply, Finsupp.single_eq_of_ne (tail_coord_ne_base_coord hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective tail_coord_injective b s

theorem complete_index_base_coord (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    completeIndex p hn e b (baseCoord4 hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (tailCoord s).1.2 := by
  rw [completeIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact tail_coord_ne_base_coord hn s hs), add_zero]

theorem index_weight_complete_index_of_lt (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => coordWeight p (tailCoord s)) b < e) : indexWeight p 1 (completeIndex p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * coordWeight p (tailCoord s) =
      p * ((∑ s, b s * p ^ (tailCoord s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((tailCoord s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [finsupp_weight_eq_sum_univ, key] at hb
  have hM : ∑ s, b s * p ^ (tailCoord s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (tailCoord s).1.2 : ℕ) : ℝ) < p * ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [index_weight_eq_base_add_sum_tail hn 1, complete_index_base_coord]
  simp only [complete_index_tail_coord, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, coord_weight_base_coord, hpn]
  push_cast
  field_simp
  ring

theorem volume_le_card_exact_weight_indices (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, coordWeight p (tailCoord (n := n) s)) ≤
      (exactWeightIndices p n e).ncard := by
  have hw : ∀ s, 0 < coordWeight p (tailCoord (n := n) s) := fun s => coord_weight_pos (p := p) _
  have h1 := volume_le_ncard_weight_lt hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_binary_tail_indices hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (completeIndex p hn e) (fun b hb => index_weight_complete_index_of_lt hn e b hb) ?_
    ((finite_index_weight_le (p := p) (dep := binaryDepth n) (e : ℝ)).subset fun a (ha : indexWeight p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← complete_index_tail_coord (p := p) hn e b s, h, complete_index_tail_coord]

theorem restricted_ncard_lt_of_tilted_bound (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (hLamLowerBound : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)) :
    d * (restrictedWeightIndices p n e ν).ncard < (exactWeightIndices p n e).ncard := by
  have hInd2 := restricted_indices_tilted_upper_bound (p := p) hn hLamLowerBound e ν
  have hDegreeEstimate := volume_le_card_exact_weight_indices (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h hInd2
  have hEPos : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg hLamLowerBound (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := hEPos.trans_le heE
  have hLamPos3 : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos hLamPos3 n).le (pow_nonneg hEPos.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, coordWeight p (tailCoord (n := n) s) := Finset.prod_pos fun s _ => coord_weight_pos (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) * (E ^ (2 * n - 1) / ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, coordWeight p (tailCoord (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, coordWeight p (tailCoord (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (restrictedWeightIndices p n e ν).ncard : ℕ) : ℝ) < (exactWeightIndices p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hInd2 (Nat.cast_nonneg d)).trans_lt (hmid.trans_le hDegreeEstimate)
  exact_mod_cast hfin

end Count

theorem aux_dimension_of_tilted_bound : LambdaAuxiliaryCriterion := by
  intro n d e ν lam hn he hLamLowerBound h
  exact aux_exists_of_index_count n d e ν fun p _ => restricted_ncard_lt_of_tilted_bound (p := p) hn he hLamLowerBound h

end ArithmeticCore.Roth2
