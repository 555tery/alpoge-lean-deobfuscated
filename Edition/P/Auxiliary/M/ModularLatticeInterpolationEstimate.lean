/- Reading edition
Combines bounds on shifted pairs of monotone lattice paths with a finite merging estimate
to find a nonnegative parameter where the relative measure is arbitrarily small.
-/

module

public import P.Auxiliary.S.SubmodularLatticeChainMerging
public import P.Auxiliary.R.RelativeMeasureOnModularLattices

@[expose] public section

open Finset
open scoped ENNReal
namespace AuxiliaryTheory.PlanarValuation.LatticeInterpolation

instance {L L' : Type*} [Lattice L] [Lattice L'] [IsModularLattice L] [IsModularLattice L'] :
    IsModularLattice (L × L') where
  sup_inf_le_assoc_of_le _ _ h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le _ h.1, IsModularLattice.sup_inf_le_assoc_of_le _ h.2⟩

variable {L : Type*} [Lattice L]

structure InterpolationData (M : RelativeMeasure L) (s t v C : ℝ) (P₀ P₁ P Q₀ Q₁ Q : ℝ → L) (B : L) : Prop where
  hs : 0 < s
  ht : 0 < t
  hst : s + t = 1
  hWitness : 0 ≤ v
  hC : 0 ≤ C
  monoPLeft : Monotone P₀
  monoPRight : Monotone P₁
  monoP : Monotone P
  monoQLeft : Monotone Q₀
  monoQRight : Monotone Q₁
  mQ : Monotone Q
  col : ∀ a a', P (s * a + t * a') ≤ P₀ a ⊔ P₁ a' ⊔ B
  row : ∀ a a' Λ, Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ) ≤ Q (s * a + t * a')
  botLeft : B ≤ Q₀ 0
  botRight : B ≤ Q₁ 0
  bot : B ≤ Q 0
  valLeft : ∀ a a', M.rel (P₀ a) (Q₀ a') = .ofReal (v * Real.exp (a - a'))
  valRight : ∀ a a', M.rel (P₁ a) (Q₁ a') = .ofReal (v * Real.exp (a - a'))
  val : ∀ a a', M.rel (P a) (Q a') = .ofReal (v * Real.exp (a - a'))
  crossLeftRight : ∀ a a', M.rel (P₀ a) (Q₁ a') ≤ .ofReal (C * Real.exp (a - a'))
  crossRightLeft : ∀ a a', M.rel (P₁ a) (Q₀ a') ≤ .ofReal (C * Real.exp (a - a'))

namespace InterpolationData
variable {M : RelativeMeasure L} {s t v C : ℝ} {P₀ P₁ P Q₀ Q₁ Q : ℝ → L} {B : L}

theorem symm (h : InterpolationData M s t v C P₀ P₁ P Q₀ Q₁ Q B) : InterpolationData M t s v C P₁ P₀ P Q₁ Q₀ Q B :=
  { h with
    hs := h.ht, ht := h.hs, hst := by rw [add_comm, h.hst]
    monoPLeft := h.monoPRight, monoPRight := h.monoPLeft, monoQLeft := h.monoQRight, monoQRight := h.monoQLeft
    col := fun a a' => by rw [add_comm, sup_comm (P₁ a)]; exact h.col a' a
    row := fun a a' Λ => by rw [add_comm, sup_comm (P₁ Λ), inf_comm (Q₁ a)]; exact h.row a' a Λ
    botLeft := h.botRight, botRight := h.botLeft, valLeft := h.valRight, valRight := h.valLeft, crossLeftRight :=
        h.crossRightLeft, crossRightLeft := h.crossLeftRight }

def pair2 (P₀ P₁ Q₀ Q₁ : ℝ → L) (B T : L) (y a : ℝ) : L × L :=
  (P₀ a ⊔ P₁ (a - y) ⊔ B, Q₀ a ⊓ Q₁ (a + y) ⊓ T)

variable (h : InterpolationData M s t v C P₀ P₁ P Q₀ Q₁ Q B)
include h

theorem pair_monotone (T : L) (y : ℝ) : Monotone (pair2 P₀ P₁ Q₀ Q₁ B T y) := fun _ _ hab =>
  ⟨sup_le_sup_right (sup_le_sup (h.monoPLeft hab) (h.monoPRight (by linarith))) _,
    inf_le_inf_right _ (inf_le_inf (h.monoQLeft hab) (h.monoQRight (by linarith)))⟩

theorem shifted_le_pair_fst (T : L) (y a : ℝ) : P (a - t * y) ≤ (pair2 P₀ P₁ Q₀ Q₁ B T y a).1 := by
  have e : a - t * y = s * a + t * (a - y) := by linear_combination (-a) * h.hst
  rw [e]; exact h.col _ _

variable [IsModularLattice L]

theorem row_inf_sup_base_le {a a' Λ b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : s * a + t * a' ≤ b) :
    Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ ⊔ B) ≤ Q b := by
  have hB : B ≤ Q₀ a ⊓ Q₁ a' := le_inf (h.botLeft.trans (h.monoQLeft ha)) (h.botRight.trans (h.monoQRight ha'))
  have h0 : 0 ≤ s * a + t * a' := add_nonneg (mul_nonneg h.hs.le ha) (mul_nonneg h.ht.le ha')
  rw [inf_comm, sup_comm _ B, sup_inf_assoc_of_le _ hB, inf_comm]
  exact sup_le (h.bot.trans (h.mQ (h0.trans hb))) ((h.row a a' Λ).trans (h.mQ hb))

theorem pair_snd_le {y a Λ b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : a + t * y ≤ b) :
    (pair2 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤ Q b :=
  h.row_inf_sup_base_le ha (add_nonneg ha hy) (le_of_eq_of_le (by linear_combination a * h.hst) hb)

theorem rel_pair_le_exp {y a Λ : ℝ} (hy : 0 ≤ y) (h0 : 0 ≤ a) (ha : a ≤ Λ) :
    M.rel (pair2 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).1 (pair2 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤
      .ofReal (v + (v + 2 * C) * Real.exp (-y)) := by
  have hWitness := h.hWitness
  have hC := h.hC
  have hB : B ≤ Q₀ a ⊓ Q₁ (a + y) := le_inf (h.botLeft.trans (h.monoQLeft h0)) (h.botRight.trans (h.monoQRight (by linarith)))
  simp only [pair2]
  rw [M.inf_right_eq_of_le (sup_le_sup_right (sup_le_sup (h.monoPLeft ha) (h.monoPRight (by linarith))) B), M.sup_left_eq_of_le _ hB]
  have e₁ : a - (a + y) = -y := by ring
  have e₂ : a - y - a = -y := by ring
  have h₃ : M.rel (P₁ (a - y)) (Q₁ (a + y)) ≤ .ofReal (v * Real.exp (-y)) := by
    rw [h.valRight]; gcongr; linarith
  calc _ ≤ M.rel (P₀ a) (Q₀ a) + M.rel (P₀ a) (Q₁ (a + y)) +
        (M.rel (P₁ (a - y)) (Q₀ a) + M.rel (P₁ (a - y)) (Q₁ (a + y))) :=
        (M.rel_sup_left_le _ _ _).trans (add_le_add (M.rel_inf_right_le_add _ _ _) (M.rel_inf_right_le_add _ _ _))
    _ ≤ .ofReal v + .ofReal (C * Real.exp (-y)) + (.ofReal (C * Real.exp (-y)) + .ofReal (v * Real.exp (-y))) := by
        gcongr
        · simp [h.valLeft]
        · simpa only [e₁] using h.crossLeftRight a (a + y)
        · simpa only [e₂] using h.crossRightLeft (a - y) a
    _ = _ := by
        rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> first | positivity | skip
        congr 1; ring

omit [IsModularLattice L] in
theorem grid_lower_bound {η : ℝ} (hη : 0 ≤ η) {k l : ℕ} (hk : k ≤ l + 1) : l * η ≤ (l + 1 : ℕ) * (η / s) - t * (k * η) := by
  have hs := h.hs
  have ht := h.ht
  have hk' : (k : ℝ) ≤ (l + 1 : ℕ) := by exact_mod_cast hk
  have e : η / s = η + t * (η / s) := by field_simp; linear_combination (-η) * h.hst
  have h₁ : η ≤ η / s := by rw [e]; exact le_add_of_nonneg_right (by positivity)
  have h₂ : k * η ≤ (l + 1 : ℕ) * (η / s) := by gcongr
  rw [e]; push_cast at *; nlinarith

omit [IsModularLattice L] in
theorem grid_upper_bound {η : ℝ} (hη : 0 ≤ η) {k i q n : ℕ} (hq : t * n ≤ q) (hn : i + q + k ≤ n) :
    i * (η / s) + t * (k * η) ≤ (i + q : ℕ) * η := by
  have hs := h.hs
  have ht := h.ht
  have hst := h.hst
  have hn' : (i : ℝ) + q + k ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h₁ : t * (i + q + s * k) ≤ q := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) hq
    nlinarith
  have h₂ : i + s * t * k ≤ s * (i + q) := by
    have e : (i : ℝ) = s * i + t * i := by linear_combination (-i : ℝ) * hst
    have e' : (q : ℝ) = s * q + t * q := by linear_combination (-q : ℝ) * hst
    nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (div_nonneg hη hs.le)
  push_cast
  calc _ = (i + s * t * k) * (η / s) := by field_simp
    _ ≤ _ := h₃
    _ = _ := by field_simp

theorem rel_add_le_merged_pair {η Λ : ℝ} (hη : 0 ≤ η) {k l n p q : ℕ} (hk : k ≤ l + 1) (hn : l + 1 + k ≤ n) (hp : s * n ≤ p)
    (hq : t * n ≤ q) (hl : l + 1 < p + q) {z : ℕ → L × L}
    (hz : IsChainMerge (fun i : ℕ => pair2 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
      (fun j : ℕ => pair2 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) p q z) [BoundedOrder L] :
    M.rel ((P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B)) (P (l * η) ⊔ Q (l * η + η)) + .ofReal (v * Real.exp (-η)) ≤
      M.rel (z (l + 1)).1 (z (l + 1)).2 := by
  have hs := h.hs
  have ht := h.ht
  have hy : 0 ≤ k * η := by positivity
  have level : ∀ i j : ℕ, s * (i * (η / s)) + t * (j * (η / t)) = (i + j : ℕ) * η := fun i j => by
    push_cast; field_simp
  have e₁ : l * η + η = (l + 1 : ℕ) * η := by push_cast; ring
  have up : (z (l + 1)).2 ≤ Q (l * η + η) := by
    refine (hz.le _ hl (⊤, Q (l * η + η)) (fun i _ j _ e => ⟨le_top, ?_⟩) (fun i _ e => ⟨le_top, ?_⟩)
      (fun j _ e => ⟨le_top, ?_⟩)).2
    · refine le_trans ?_ (h.row_inf_sup_base_le (Λ := Λ) (a := i * (η / s)) (a' := j * (η / t)) (by positivity) (by positivity)
        (by rw [level i j, e, e₁]))
      exact le_inf (inf_le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    · exact h.pair_snd_le hy (by positivity) (by rw [e₁, ← e]; exact h.grid_upper_bound hη hq (by omega))
    · rw [sup_comm (P₀ Λ)]
      exact h.symm.pair_snd_le hy (by positivity) (by rw [e₁, ← e, add_comm p]; exact h.symm.grid_upper_bound hη hp (by omega))
  have low : P (l * η) ≤ (z (l + 1)).1 := by
    refine (hz.ge _ hl (P (l * η), ⊥) (fun i _ j _ e => ⟨?_, bot_le⟩) (fun _ => ⟨?_, bot_le⟩)
      (fun _ => ⟨?_, bot_le⟩)).1
    · obtain rfl : l = i + j := by omega
      rw [← level]
      exact (h.col _ _).trans (sup_le (sup_le_sup (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_left))
        (le_sup_of_le_left le_sup_right))
    · exact (h.monoP (h.grid_lower_bound hη hk)).trans (h.shifted_le_pair_fst _ _ _)
    · exact (h.monoP (h.symm.grid_lower_bound hη hk)).trans (h.symm.shifted_le_pair_fst _ _ _)
  have meet : (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) ≤ (z (l + 1)).1 := by
    have h₀ : ∀ {a}, l * η ≤ a → (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) ≤ P₀ a ⊔ P₁ (a - k * η) ⊔ B := fun ha =>
      inf_le_left.trans (sup_le_sup_right (le_sup_of_le_left (h.monoPLeft ha)) _)
    have h₁ : ∀ {a}, l * η ≤ a → (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) ≤ P₁ a ⊔ P₀ (a - k * η) ⊔ B := fun ha =>
      inf_le_right.trans (sup_le_sup_right (le_sup_of_le_left (h.monoPRight ha)) _)
    refine (hz.ge _ hl (_, ⊥) (fun i _ j _ e => ⟨?_, bot_le⟩) (fun _ => ⟨h₀ ?_, bot_le⟩)
      (fun _ => ⟨h₁ ?_, bot_le⟩)).1
    · obtain rfl : l = i + j := by omega
      rcases le_total (i * (η / s)) (j * (η / t)) with hij | hij
      · refine le_sup_of_le_right (h₁ ?_)
        rw [← level]
        exact (add_le_add_left (mul_le_mul_of_nonneg_left hij hs.le) _).trans_eq (by rw [← add_mul, h.hst, one_mul])
      · refine le_sup_of_le_left (h₀ ?_)
        rw [← level]
        exact (add_le_add_right (mul_le_mul_of_nonneg_left hij ht.le) _).trans_eq (by rw [← add_mul, h.hst, one_mul])
    · exact (h.grid_lower_bound hη hk).trans (sub_le_self _ (by positivity))
    · exact (h.symm.grid_lower_bound hη hk).trans (sub_le_self _ (by positivity))
  have e₂ : -η = l * η - (l * η + η) := by ring
  rw [e₂, ← h.val, ← M.sup (P _), ← M.sup _ (P _ ⊔ _), ← M.add le_sup_right le_sup_right, ← sup_assoc, M.sup]
  exact M.mono (sup_le meet low) up

theorem exists_nonneg_rel_add_exp_le {η : ℝ} (hη : 0 ≤ η) (k N : ℕ) (hN : 0 < N) [BoundedOrder L] : ∃ a ≥ 0,
    M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + η)) + .ofReal (v * Real.exp (-η)) ≤
      .ofReal ((N + 2 * k + 3) / N * (v + (v + 2 * C) * Real.exp (-(k * η)))) := by
  have hs := h.hs
  have ht := h.ht
  have hWitness := h.hWitness
  have hC := h.hC
  set n := N + 2 * k + 1 with hn
  set p := ⌈s * n⌉₊
  set q := ⌈t * n⌉₊
  have hp : s * n ≤ p := Nat.le_ceil _
  have hq : t * n ≤ q := Nat.le_ceil _
  have hsum : (n : ℝ) = s * n + t * n := by linear_combination (-n : ℝ) * h.hst
  have hle : n ≤ p + q := by exact_mod_cast (by linarith : (n : ℝ) ≤ p + q)
  have hPAddQUpper : (p : ℝ) + q ≤ N + 2 * k + 3 := by
    have h₁ : (p : ℝ) < s * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : (q : ℝ) < t * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ : (n : ℝ) = N + 2 * k + 1 := by rw [hn]; push_cast; ring
    linarith
  set Λ := p * (η / s) + q * (η / t)
  set w := v + (v + 2 * C) * Real.exp (-(k * η))
  have hw : 0 ≤ w := by positivity
  obtain ⟨z, hz, hsum⟩ := exists_merge_sum_le (fun A : L × L => M.rel A.1 A.2) (fun A A' => M.rel_sup_add_rel_inf_le _ _ _ _)
    (x := fun i : ℕ => pair2 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
    (y := fun j : ℕ => pair2 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t)))
    (fun i j hij => h.pair_monotone _ _ (by gcongr)) (fun i j hij => h.symm.pair_monotone _ _ (by gcongr)) p q
  have hsum' : ∑ m ∈ range (p + q), M.rel (z m).1 (z m).2 ≤ .ofReal ((N + 2 * k + 3) * w) := by
    refine hsum.trans ((add_le_add (sum_le_card_nsmul _ _ (.ofReal w) fun i hi => ?_)
      (sum_le_card_nsmul _ _ (.ofReal w) fun j hj => ?_)).trans ?_)
    · have hi := (mem_range.1 hi).le
      exact h.rel_pair_le_exp (by positivity) (by positivity) (le_add_of_le_of_nonneg (by gcongr) (by positivity))
    · have hj := (mem_range.1 hj).le
      rw [sup_comm (P₀ Λ)]
      exact h.symm.rel_pair_le_exp (by positivity) (by positivity) (le_add_of_nonneg_of_le (by positivity) (by gcongr))
    · rw [card_range, card_range, ← add_nsmul, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      gcongr; exact_mod_cast hPAddQUpper
  have hmid : ∑ m ∈ Ico (k + 1) (k + 1 + N), M.rel (z m).1 (z m).2 ≤
      ∑ _m ∈ Ico (k + 1) (k + 1 + N), ENNReal.ofReal ((N + 2 * k + 3) / N * w) := by
    refine (sum_le_sum_of_subset fun m hm => mem_range.2 (by have := mem_Ico.1 hm; omega)).trans (hsum'.trans ?_)
    rw [sum_const, Nat.card_Ico, add_tsub_cancel_left, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine le_of_eq (congrArg _ ?_)
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨m, hm, hm'⟩ := ENNReal.exists_le_of_sum_le (nonempty_Ico.2 (by omega)) hmid
  have hm := mem_Ico.1 hm
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  exact ⟨_, by positivity, (h.rel_add_le_merged_pair hη (by omega) (by omega) hp hq (by omega) hz).trans hm'⟩

theorem exists_small_rel {ε : ℝ} (hε : 0 < ε) [BoundedOrder L] :
    ∃ a ≥ 0, M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + 1)) ≤ .ofReal ε := by
  have hWitness := h.hWitness
  have hC := h.hC
  obtain ⟨η, hη, hη₁, hVEtaLeThird⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ v * η ≤ ε / 3 := by
    refine ⟨min 1 (ε / 3 / (v + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ (v + 1) * (ε / 3 / (v + 1)) := mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = _ := by field_simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (v + 2 * C) * Real.exp (-(k * η)) ≤ ε / 3 := by
    have : Filter.Tendsto (fun k : ℕ => (v + 2 * C) * Real.exp (-(k * η))) Filter.atTop (nhds ((v + 2 * C) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hη)).const_mul _
    exact (this.eventually (ge_mem_nhds (by rw [mul_zero]; positivity))).exists
  set w := v + (v + 2 * C) * Real.exp (-(k * η)) with hw
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * k + 3) * w / (ε / 3))
  have hN₀ : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨a, ha₀, ha⟩ := h.exists_nonneg_rel_add_exp_le hη.le k N (by exact_mod_cast hN₀)
  have hScaledWUpper : (N + 2 * k + 3) / N * w ≤ ε + v * Real.exp (-η) := by
    have h₁ : (2 * k + 3) * w / N ≤ ε / 3 := by
      rw [div_lt_iff₀ (by positivity)] at hN
      rw [div_le_iff₀ hN₀]; linarith
    have h₂ : v * (1 - η) ≤ v * Real.exp (-η) := by gcongr; linarith [Real.add_one_le_exp (-η)]
    have h₃ : (N + 2 * k + 3) / N * w = w + (2 * k + 3) * w / N := by field_simp; ring
    linarith
  refine ⟨a, ha₀, (M.antitone_right _ (sup_le_sup_left (h.mQ (by linarith : a + η ≤ a + 1)) _)).trans ?_⟩
  have ha' := ha.trans (ENNReal.ofReal_le_ofReal hScaledWUpper)
  rwa [ENNReal.ofReal_add hε.le (by positivity), ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at ha'

end InterpolationData
end AuxiliaryTheory.PlanarValuation.LatticeInterpolation
