/- Reading edition
Combines rational height identities, exceptional tuple criteria, height gap monotonicity
and explicit estimates for iterated growth functions to establish a conditional arithmetic
bound.
-/

import P.Vojta.R.RationalTangentHeightGapRequirements

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData Height ArithmeticCore.V.Vojta ArithmeticCore.One
open Fintype (card)

namespace rationalHeightGapBound

theorem ht_rat_eq_logHeight (q : ℚ) : ht q = logHeight₁ q := by
  simp [ht, Module.finrank_self]

theorem le_tower (h n : ℕ) : n ≤ expTower h n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem exceptional_of_zero_coord {σ F : Type} [CommRing F] {t : σ → F} {s : σ} (hs : t s = 0) : Exceptional2 1 t := by
  refine ⟨X s, X_ne_zero s, ⟨(totalDegree_X s).le, ?_⟩, by simpa using hs⟩
  simp [support_X]

theorem height_gap_of_le {σ ι : Type} [Fintype σ] [DecidableEq σ] {x : ι → ℚ} {V : Matrix σ ι ℚ} {G G' : ℝ}
    (h : HasHeightGap x V G) (hG : G' ≤ G) : HasHeightGap x V G' := by
  obtain ⟨S, o, o', h1, h2, h3⟩ := h
  exact ⟨S, o, o', h1, hG.trans h2, h3⟩

theorem growth_factor_le_two_pow (g : ℕ) :
    (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20) ≤ 2 ^ (48 * (g + 1)) := by
  have hP : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hPowFour : (g + 1) ^ 4 ≤ (2 ^ (g + 1)) ^ 4 := Nat.pow_le_pow_left hP.le 4
  have hg : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  have hSelfPow : 2 ^ (g + 1) ≤ (2 ^ (g + 1)) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hPowSixteen : 2 ^ 16 ≤ (2 ^ (g + 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  rw [mul_comm 48, pow_mul]
  generalize 2 ^ (g + 1) = P at *
  generalize hQ : P ^ 4 = Q at *
  have hP1 : 1 ≤ P := by omega
  calc (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20)
      ≤ P * (40000 * Q + P + 30 * P) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ P * (P ^ 16 * Q) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = P ^ 21 := by rw [← hQ]; ring
    _ ≤ P ^ 48 := Nat.pow_le_pow_right hP1 (by norm_num)

theorem growth_product_le_quartic (g : ℕ) :
    100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1) ≤ 20000 * (g + 1) ^ 4 := by
  have h1 : (g + 1 + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 :=
    calc (g + 1 + 1) ^ 2 ≤ (2 * (g + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (g + 1) ^ 2 := by ring
  calc 100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1)
      ≤ 100 * (g + 1) * (4 * (g + 1) ^ 2) * (50 * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    _ = 20000 * (g + 1) ^ 4 := by ring

theorem scaled_iterate_le_growth_and_four_le (growthProps : GrowthIterationProperties) (a g : ℕ) (hga : g ≤ a) :
    (g + 1) ^ g * (baseGrowth a)^[9] ((baseGrowth a)^[9] (2 ^ 2 ^ g)) ≤ ((baseGrowth a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) ∧
      4 ≤ ((baseGrowth a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) := by
  obtain ⟨hF, -, hG⟩ := growthProps a
  obtain ⟨hmono, hGrowth, hGrowthTwo, -⟩ := hG _ hF
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  have hg0 : 2 ^ g ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos hg2.le
  have hTwoLe : 2 ≤ 2 ^ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have hx : (g + 1) ^ g ≤ (baseGrowth a)^[1] (2 ^ 2 ^ g) :=
    hGrowth 0 _ _ _ (by simp only [Function.iterate_zero, id]; linarith) (by nlinarith)
  have hIterateBound3 : (g + 1) ^ g ≤ (baseGrowth a)^[18] (2 ^ 2 ^ g) := hx.trans (hmono 1 18 _ _ (by norm_num) le_rfl)
  have hxy : 1000 * ((g + 1) ^ g + (baseGrowth a)^[18] (2 ^ 2 ^ g) + (g + 1) ^ g * (baseGrowth a)^[18] (2 ^ 2 ^ g) + 1) ≤
      (baseGrowth a)^[19] (2 ^ 2 ^ g) := (hGrowthTwo 18 _ _ _ hIterateBound3 le_rfl).1
  have hN : 19 ≤ 9 ^ 9 * (3 * (g + 1) + 3) :=
    le_trans (by norm_num : 19 ≤ 9 ^ 9) (Nat.le_mul_of_pos_right _ (by omega))
  have hlast := hmono 19 _ _ (2 * 2 ^ 2 ^ g) hN (Nat.le_mul_of_pos_left _ two_pos)
  have h4 := hmono 0 (9 ^ 9 * (3 * (g + 1) + 3)) (2 * 2 ^ 2 ^ g) (2 * 2 ^ 2 ^ g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h4
  refine ⟨?_, le_trans (by linarith) h4⟩
  have hIterLe : (g + 1) ^ g * (baseGrowth a)^[18] (2 ^ 2 ^ g) ≤ (baseGrowth a)^[19] (2 ^ 2 ^ g) := by
    refine le_trans ?_ hxy
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  exact hIterLe.trans hlast

theorem mul_one_add_two_pow_le_two_pow {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (hDataZ : 4 ≤ Z) :
    c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have hW : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  have hcLe : c ≤ 2 ^ Z := hc.trans Nat.lt_two_pow_self.le
  have h1 : 1 + 2 ^ Z ^ (2 * (g + 1) + 2) ≤ 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := by
    rw [pow_succ (2 : ℕ) (Z ^ (2 * (g + 1) + 2))]
    have := Nat.one_le_two_pow (n := Z ^ (2 * (g + 1) + 2))
    linarith
  have he : Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z := by
    rw [show 2 * g + 5 = (2 * (g + 1) + 2) + 1 by ring, pow_succ]
  calc c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z * 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := Nat.mul_le_mul hcLe h1
    _ = 2 ^ (Z + (Z ^ (2 * (g + 1) + 2) + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z ^ (2 * g + 5) := Nat.pow_le_pow_right two_pos (by rw [he]; nlinarith)

end rationalHeightGapBound

open rationalHeightGapBound in
theorem rational_height_gap_bound_of_estimates : rationalHeightGapBound := by
  intro growthProps hSumAux hQuot hWittDegree hAnalytic hReductionInput hSumMul hParameterBound g σ ν _ _ _ _ ρ hcard hρ x v hx
  beta_reduce
  have hE : 2 ^ (((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      expTower 3 (10 ^ 15 * (g + 1) ^ 5) := hSumMul g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨hEBound, hESpec⟩ := scaled_iterate_le_growth_and_four_le growthProps _ g hga
  generalize hDataZ : ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE hEBound hESpec
  have hScaleLe : 10 ^ 15 * (g + 1) ^ 5 ≤ expTower 3 (10 ^ 15 * (g + 1) ^ 5) := le_tower _ _
  have hcs : card σ + card ν ≤ g := by rw [Fintype.card_sum] at hcard; exact hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  by_cases h0 : ∃ s, x (.inl s) = 0
  · left
    obtain ⟨s, hs⟩ := h0
    refine exceptional_mono (exceptional_of_zero_coord (t := x ∘ .inl) (s := s) hs) ?_
    have : 1 ≤ (g + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  push Not at h0
  have hHeightSumNonneg : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  by_cases hEventually17 : ((2 ^ Z ^ (2 * (g + 1) + 2) : ℕ) : ℝ) ≤ ∑ l, logHeight₁ (x l)
  · by_cases imported_bound_spec : ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (expTower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ)
    · exact Or.inr imported_bound_spec
    left
    push Not at imported_bound_spec
    obtain ⟨a, b, ha, hb, hlt⟩ := imported_bound_spec
    obtain ⟨ρ', x', v', f, hRedFst, hRedSnd, hRedThd, hxl, hH, hf⟩ := hReductionInput (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
    have hAnalyticApp := hAnalytic σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
    have hCardSqLe : ((card σ ^ 2 : ℕ) : ℝ) ≤ (expTower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have h1 : card σ ^ 2 ≤ (g + 1) ^ 5 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h1.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hScaleLe)
    have hAvgHeight : (∑ l, logHeight₁ (x' l)) / ((g + 1 : ℕ) : ℝ) ≤
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b - (card σ : ℝ) ^ 2 := by
      rw [hH]
      have : (∑ l, logHeight₁ (x l)) / ((g + 1 : ℕ) : ℝ) = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) := by
        push_cast; ring
      push_cast at hCardSqLe
      linarith
    have hV := hParameterBound (2 ^ (20000 * (g + 1) ^ 4 + 1)) σ (card ν + 1) (g + 1) (g + 1) (2 ^ g) (20000 * (g + 1) ^ 4)
      (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (by omega) (by omega) (by omega) hRedFst (growth_factor_le_two_pow g) (growth_product_le_quartic g)
      le_rfl hRedThd hRedSnd (by rw [hDataZ, hH]; exact hEventually17) (height_gap_of_le hAnalyticApp (by exact_mod_cast hAvgHeight))
    rw [hDataZ, hxl] at hV
    refine exceptional_mono hV ((Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE)
  · right
    intro a b ha hb
    push Not at hEventually17
    have hIter : ForwardStep (2 ^ (20000 * (g + 1) ^ 4 + 1)) (baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))
        (baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] := ⟨(growthProps _).1, fun _ => le_rfl⟩
    have hWitt := hWittDegree _ _ _ hIter (2 ^ 2 ^ g) σ ν ℚ ρ x v (hcard.trans hg0) hρ hx
    have hLogHeightLe : ∀ β : σ → σ ⊕ ν, logHeight₁ (tangentLogMinor x v β) ≤
        (((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l)) := fun β => by
      have := hQuot _ _ _ hIter _ ℚ (σ ⊕ ν) x _ (hWitt.2.2 β)
      simpa only [ht_rat_eq_logHeight] using this
    have hCardFun : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := mul_one_add_two_pow_le_two_pow g hEBound hESpec
    have hnum : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) *
        ((((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l))) ≤ (expTower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have hc : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by exact_mod_cast hCardFun
      have hIterBound : (((g + 1) ^ g * (baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
          ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤
          (expTower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := Nat.cast_le.mpr (hfin.trans hE)
      push_cast at hIterBound hEventually17 hc ⊢
      have hLe := hEventually17.le
      calc _ ≤ ((g : ℝ) + 1) ^ g * ((((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2))) := by
            refine mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)
        _ ≤ _ := by linarith
    calc placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤ ∑ β, logHeight₁ (tangentLogMinor x v β) :=
          hSumAux ℚ (σ → σ ⊕ ν) σ _ _ a b
      _ ≤ ∑ _β : σ → σ ⊕ ν, (((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l)) :=
          Finset.sum_le_sum fun β _ => hLogHeightLe β
      _ = ((card (σ → σ ⊕ ν) : ℕ) : ℝ) * ((((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (expTower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := hnum
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (expTower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
          have : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
            mul_nonneg (div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])) hHeightSumNonneg
          linarith

end ArithmeticCore.V.FourPointHypotheses
