/- Reading edition
Combines weighted span monotonicity with a decomposition of finite tail sums and the
assumed inverse and auxiliary bounds to establish the stage tail reduction.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace StageTailBoundReduction

private theorem weighted_span_bound_mono10 {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (evalSpace p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : WittWeightBound p K n w c a) (hc : c ≤ c') : WittWeightBound p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem sum_fin_ge_split_first {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end StageTailBoundReduction

open StageTailBoundReduction in
theorem stage_tail_bound_reduction : StageTailBoundReduction := by
  intro hSL hL4 hFAuxiliary hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁ hjs hVanish2
  have hJLt2 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, hAdd2, hmul, -⟩ := hSL p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.auxiliary z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.auxiliary z j with haEq8
  have hcol : ν * a = P.auxiliary z j := by rw [haEq8, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have hZeroTerm : ∀ c : ℕ, WittWeightBound p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact weighted_span_bound_mono10 hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, WittWeightBound p K (m + 1) w c (f l)) →
      WittWeightBound p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (WittWeightBound p K (m + 1) w c) (fun x y hx hy => (hAdd2 c x y hx hy).1) (hZeroTerm c)
      fun l _ => hf l
  have hx := hC.elements.1
  have hEntryBound : ∀ l i, WittWeightBound p K (m + 1) w (g + g : ℕ) (P.auxiliary z j l i) := by
    intro l i
    have hfr : WittWeightBound p K (m + 1) w g (P.eventual_base_mem z j l i) := by
      unfold Wiring.eventual_base_mem
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact weighted_span_bound_mono10 hmono h1 (Nat.cast_nonneg _)
      · exact hZeroTerm g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, WittWeightBound p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [haEq8, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (hEntryBound l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have hNuEq5 : ∀ l, P.auxiliary z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, Wiring.auxiliary, Wiring.eventual_base_mem, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [haEq8, Matrix.mul_apply, hNuEq5]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have hVanishCriterion : ∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.IsStageIndex p m T (j + 1) I := by
    intro I hd
    by_cases hSlotLarge : ∃ k, T * p ^ m ≤ slotDegree p I k
    · exact Or.inl hSlotLarge
    push Not at hSlotLarge
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, slotDegree p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [sum_fin_ge_split_first hJLt2] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : slotDegree p I ⟨j, hJLt2⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.shapeSpec.2.2.2.2.2.1 ⟨j, hJLt2⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, hJLt2⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, hJLt2⟩, σ k * slotDegree p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, hJLt2⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hSlotLarge k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * slotDegree p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, hJLt2⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, hJLt2⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have hMJ := Nat.mul_le_mul_left (σ ⟨j, hJLt2⟩) hd'
    have hLogBound := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have hLimitAux2 : ∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, slotDegree p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m → (segmentPoint p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact hVanish2 ⟨I, hI, hVanishCriterion I (by omega), rfl⟩
  intro I hI hOff2
  have h := hFAuxiliary hSL hL4 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g)) ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat hLimitAux2 I hI (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have h6 : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end ArithmeticCore.FixedDegree2
