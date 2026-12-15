/- Reading edition
Counts fixed-size subsets containing an index, evaluates sums over their ordered
enumerations, and bounds products of monotone nonnegative sequences over selected indices.
-/

module
public import P.Roth.S.SubspaceMinimaAndWedgeRigidity

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2
open Finset

theorem card_powerset_card_filter_mem {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hUnivEq : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [hUnivEq, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have hiNotA : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have hiNotB : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert hiNotA, erase_insert hiNotB] using this

theorem sum_constant_family_eq_sum_subset {n p : ℕ} (φ : Fin n → ℝ) (S : SubsetIndex n p) :
    ∑ a : Fin p, φ (fixedCardSubsetEnumeration n p (subsetEquivFin n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : fixedCardSubsetEnumeration n p (subsetEquivFin n p S) = S.1.orderEmbOfFin S.2 := by
    simp [fixedCardSubsetEnumeration]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem sum_sum_constant_family_eq_choose_mul_sum {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (fixedCardSubsetEnumeration n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (subsetEquivFin n p).sum_comp]
  simp_rw [sum_constant_family_eq_sum_subset]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, card_powerset_card_filter_mem hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem add_le_apply_add_of_strict_mono {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := add_le_apply_add_of_strict_mono f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem order_emb_val_add_card_le {n p : ℕ} (J : Finset (Fin n)) (hIndexJ : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin hIndexJ a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin hIndexJ b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin hIndexJ).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := add_le_apply_add_of_strict_mono _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin hIndexJ ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem prod_mul_le_of_mem_before_tail {n k p : ℕ} (hkp : k + p = n) (hOneLeK8 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (hNonneg20 : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (hIndexJ : J.card = p) (hExistsLtK : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin hIndexJ a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin hIndexJ 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, hiJ, hik⟩ := hExistsLtK
    have hz : J.orderEmbOfFin hIndexJ 0 = J.min' ⟨i, hiJ⟩ :=
      orderEmbOfFin_zero hIndexJ (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i hiJ
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin hIndexJ a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => hNonneg20 _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := order_emb_val_add_card_le J hIndexJ a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin hIndexJ a.succ) := prod_nonneg fun a _ => hNonneg20 _
  rw [← hk]
  calc f (J.orderEmbOfFin hIndexJ 0) * (∏ a : Fin q, f (J.orderEmbOfFin hIndexJ a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact hNonneg20 _
        · exact hNonneg20 _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem constant_family_injective2 (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (fixedCardSubsetEnumeration n s I) := by
  unfold fixedCardSubsetEnumeration
  exact (Finset.orderEmbOfFin _ _).injective

theorem two_le_choose_sub {n k : ℕ} (hk : k < n) (hOneLeK8 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem choose_mul_factorial_le_factorial {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem factorial_exponent_sum_le_product (n d C₃ cExp : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * cExp + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + cExp + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + cExp + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg cExp : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have hNonneg20 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + cExp + 1
  set dPlusOne : ℝ := (d : ℝ) + 1
  set factPlusOne : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * dPlusOne * factPlusOne
  have hcb : 1 ≤ cc * dPlusOne := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ dPlusOne * factPlusOne := one_le_mul_of_one_le_of_one_le hb hf
  have hOneLeQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have hccLeQ : cc ≤ Q := by
    have : cc * 1 ≤ cc * (dPlusOne * factPlusOne) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : factPlusOne ≤ Q := by
    have : 1 * factPlusOne ≤ (cc * dPlusOne) * factPlusOne := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have hProdLeQ : dPlusOne * factPlusOne ≤ Q := by
    have : 1 * (dPlusOne * factPlusOne) ≤ cc * (dPlusOne * factPlusOne) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : dPlusOne ≤ Q := by
    have : dPlusOne * 1 ≤ dPlusOne * factPlusOne := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have hnNonneg : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left hccLeQ hnNonneg
  have a2 : (n : ℝ) * (dPlusOne * factPlusOne) ≤ n * Q := mul_le_mul_of_nonneg_left hProdLeQ hnNonneg
  have a3 : (n : ℝ) ^ 2 * dPlusOne ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have hSuccLe : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left hOneLeQ (by linarith)
  have hC3Le : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have hExpandEq : (n : ℝ) * dPlusOne * (n.factorial + n) = n * (dPlusOne * factPlusOne) - n * dPlusOne + n ^ 2 * dPlusOne := by
    simp only [factPlusOne]; ring
  have a7 : (0 : ℝ) ≤ n * dPlusOne := by positivity
  have hQExpand : cc * (n + 2) ^ 2 * dPlusOne * factPlusOne = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [hQExpand]
  nlinarith

end ArithmeticCore.Roth2.Subspace2
