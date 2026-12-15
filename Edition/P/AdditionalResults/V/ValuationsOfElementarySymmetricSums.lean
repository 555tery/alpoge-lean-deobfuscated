/- Reading edition
Proves that the elementary symmetric sum indexed by the number of entries below or at a
valuation threshold has valuation equal to their summed valuations.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G.ArithmeticEstimates

theorem esymm_zero_eq_one {R : Type} [CommSemiring R] (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_cons_succ {R : Type} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem esymm_eq_zero_of_card_lt2 {R : Type} [CommSemiring R] (s : Multiset R) (k : ℕ) (h : Multiset.card s < k) :
    s.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem coe_add_le_add2 {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem coe_add_lt_add {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) < X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) < X + Y := by
  induction X using WithTop.recTopCoe with
  | top => induction Y using WithTop.recTopCoe with
    | top => simp
    | coe y => simp
  | coe x => induction Y using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      norm_cast at h1 h2 ⊢
      omega

theorem coe_add_lt_of_le_of_lt {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) < Y) :
    ((a + b : ℤ) : WithTop ℤ) < X + Y := by
  rw [add_comm a b, add_comm X Y]; exact coe_add_lt_add h2 h1

section
variable {F : Type} [Field F] (w : AddValuation F (WithTop ℤ))

theorem le_valuation_add {z : WithTop ℤ} {x y : F} (h1 : z ≤ w x) (h2 : z ≤ w y) : z ≤ w (x + y) :=
  le_trans (le_min h1 h2) (w.map_add x y)

theorem lt_valuation_add {z : WithTop ℤ} {x y : F} (h1 : z < w x) (h2 : z < w y) : z < w (x + y) :=
  lt_of_lt_of_le (lt_min h1 h2) (w.map_add x y)

theorem valuation_multiset_prod (s : Multiset F) : w s.prod = (s.map w).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [w.map_mul, ih]

open Classical in
theorem esymm_valuation_bounds_at_threshold (t0 : ℤ) (s : Multiset F) :
    ∃ σ : ℤ, ((s.filter fun x => w x ≤ (t0 : WithTop ℤ)).map w).sum = (σ : WithTop ℤ) ∧
      w (s.esymm (s.filter fun x => w x ≤ (t0 : WithTop ℤ)).card) = (σ : WithTop ℤ) ∧
      (∀ j : ℕ, 1 ≤ j → ((σ + j * t0 : ℤ) : WithTop ℤ) <
        w (s.esymm ((s.filter fun x => w x ≤ (t0 : WithTop ℤ)).card + j))) ∧
      (∀ i : ℕ, i ≤ (s.filter fun x => w x ≤ (t0 : WithTop ℤ)).card →
        ((σ - (((s.filter fun x => w x ≤ (t0 : WithTop ℤ)).card : ℤ) - i) * t0 : ℤ) : WithTop ℤ)
          ≤ w (s.esymm i)) := by
  induction s using Multiset.induction with
  | empty =>
    refine ⟨0, by simp, by simp [esymm_zero_eq_one], ?_, ?_⟩
    · intro j hj
      rw [esymm_eq_zero_of_card_lt2 _ _ (by simp; omega), w.map_zero]
      exact WithTop.coe_lt_top _
    · intro i hi
      simp at hi
      subst hi
      simp [esymm_zero_eq_one]
  | cons a s ih =>
    obtain ⟨σ, hsum, hE, hS, hB⟩ := ih
    set m := (s.filter fun x => w x ≤ (t0 : WithTop ℤ)).card with hm
    by_cases ha : w a ≤ (t0 : WithTop ℤ)
    · obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (WithTop.coe_ne_top) ha)
      rw [← hα] at ha
      have hαt : α ≤ t0 := by exact_mod_cast ha
      rw [Multiset.filter_cons_of_pos _ (by rw [← hα]; exact_mod_cast hαt)]
      rw [Multiset.card_cons, ← hm]
      refine ⟨α + σ, ?_, ?_, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.sum_cons, hsum, ← hα, WithTop.coe_add]
      · rw [esymm_cons_succ, w.map_add_eq_of_lt_right]
        · rw [w.map_mul, ← hα, hE, WithTop.coe_add]
        · rw [w.map_mul, ← hα, hE, ← WithTop.coe_add]
          refine lt_of_le_of_lt ?_ (hS 1 le_rfl)
          exact_mod_cast (by omega : α + σ ≤ σ + ((1 : ℕ) : ℤ) * t0)
      · intro j hj
        rw [show m + 1 + j = (m + j) + 1 by omega, esymm_cons_succ]
        apply lt_valuation_add
        · refine lt_of_le_of_lt ?_ (hS (j + 1) (by omega))
          have : (α + σ + (j : ℤ) * t0) ≤ σ + ((j + 1 : ℕ) : ℤ) * t0 := by push_cast; nlinarith
          exact_mod_cast this
        · rw [w.map_mul, ← hα, show α + σ + (j : ℤ) * t0 = α + (σ + j * t0) by ring]
          exact coe_add_lt_of_le_of_lt le_rfl (hS j hj)
      · intro i hi
        rcases i with _ | k
        · rw [esymm_zero_eq_one, w.map_one]
          have h0 := hB 0 (Nat.zero_le _)
          rw [esymm_zero_eq_one, w.map_one] at h0
          have hNonpos : σ - ((m : ℤ) - ((0 : ℕ) : ℤ)) * t0 ≤ 0 := by exact_mod_cast h0
          have : α + σ - (((m + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * t0 ≤ 0 := by push_cast at hNonpos ⊢; nlinarith
          exact_mod_cast this
        · rw [esymm_cons_succ]
          apply le_valuation_add
          · rcases Nat.lt_or_ge k m with hk | hk
            · refine le_trans ?_ (hB (k + 1) (by omega))
              have : α + σ - (((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) * t0 ≤
                  σ - ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) * t0 := by push_cast; nlinarith
              exact_mod_cast this
            · have hkm : k = m := by omega
              rw [hkm]
              refine le_of_lt (lt_of_le_of_lt ?_ (hS 1 le_rfl))
              have : α + σ - (((m + 1     : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) * t0 ≤
                  σ + ((1 : ℕ) : ℤ) *     t0 := by push_cast; nlinarith
              exact_mod_cast this
          · rw [w.map_mul, ← hα]
            have := hB k (by omega)
            rw [show α + σ - (((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) * t0 =
              α + (σ - ((m : ℤ) - (k : ℤ)) * t0) by push_cast; ring]
            exact coe_add_le_add2 le_rfl this
    · have ha' : (t0 : WithTop ℤ) < w a := lt_of_not_ge ha
      rw [Multiset.filter_cons_of_neg (p := fun x => w x ≤ (t0 : WithTop ℤ)) s ha, ← hm]
      have hValEsymm : ∀ j : ℕ, ((σ + j * t0 : ℤ) : WithTop ℤ) ≤ w (s.esymm (m + j)) := by
        intro j
        rcases j with _ | j
        · simp [hE]
        · exact le_of_lt (hS (j + 1) (by omega))
      refine ⟨σ, hsum, ?_, ?_, ?_⟩
      · rcases hM6 : m with _ | k
        · rw [esymm_zero_eq_one]; rw [hM6, esymm_zero_eq_one] at hE; exact hE
        · rw [esymm_cons_succ, w.map_add_eq_of_lt_left]
          · rw [← hM6]; exact hE
          · rw [← hM6, hE, w.map_mul]
            have := hB k (by omega)
            rw [show σ = t0 + (σ - ((m : ℤ) - (k : ℤ)) * t0) by rw [hM6]; push_cast; ring]
            exact coe_add_lt_add ha' this
      · intro j hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [show m + (j' + 1) = (m + j') + 1 by omega, esymm_cons_succ]
        apply lt_valuation_add
        · rw [show m + j' + 1 = m + (j' + 1) by omega]; exact hS _ hj
        · rw [w.map_mul, show σ + ((j' + 1 : ℕ) : ℤ) * t0 = t0 + (σ + (j' : ℤ) * t0) by push_cast; ring]
          exact coe_add_lt_add ha' (hValEsymm j')
      · intro i hi
        rcases i with _ | k
        · rw [esymm_zero_eq_one]; have := hB 0 (Nat.zero_le _); rw [esymm_zero_eq_one] at this; exact this
        · rw [esymm_cons_succ]
          apply le_valuation_add
          · exact hB (k + 1) hi
          · rw [w.map_mul, show σ - ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) * t0 =
                t0 + (σ - ((m : ℤ) - (k : ℤ)) * t0) by push_cast; ring]
            exact coe_add_le_add2 ha'.le (hB k (by omega))

end

end CyclicIsogenyBounds.G.ArithmeticEstimates

namespace CyclicIsogenyBounds.G

theorem esymm_valuation_eq_filtered_sum : CyclicIsogenyBounds.G.ValuationBoundStatement := by
  intro F _ w s t
  induction t using WithTop.recTopCoe with
  | top =>
    rw [Multiset.filter_eq_self.2 (fun _ _ => le_top)]
    simp [Multiset.esymm, Multiset.powersetCard_self, CyclicIsogenyBounds.G.ArithmeticEstimates.valuation_multiset_prod]
  | coe t0 =>
    obtain ⟨σ, hsum, hE, -, -⟩ := CyclicIsogenyBounds.G.ArithmeticEstimates.esymm_valuation_bounds_at_threshold w t0 s
    rw [hsum]
    convert hE

end CyclicIsogenyBounds.G
