/- Reading edition
Combines explicit quotient curve invariant formulas with finite and infinite place
estimates to control the height of the quotient j-expression in terms of the original
j-invariant and p.
-/

module
public import P.Consequences.C.CyclicQuotientTorsionHeightInputs
public import P.Arithmetic.H.HeightOfRootsWithHomogeneousCoefficients

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module WeierstrassCurve Height Finset
open scoped Classical

variable {L : Type} [Field L]

private noncomputable def shiftedXCoord (W : WeierstrassCurve L) (T : W.toAffine.Point) (k : ℕ) : L :=
  (k • T).xRep 0 + W.b₂ / 12

private lemma quotient_curve_b4 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (cyclicQuotientCurve W p T).b₄ = W.b₄ - 5 * torsionQuadraticSum W p T := by
  simp only [cyclicQuotientCurve, WeierstrassCurve.b₄]
  ring

private lemma quotient_curve_b6 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (cyclicQuotientCurve W p T).b₆ =
      W.b₆ - 2 * W.b₂ * torsionQuadraticSum W p T - 14 * torsionCubicSum W p T := by
  simp only [cyclicQuotientCurve, WeierstrassCurve.b₆, WeierstrassCurve.b₂]
  ring

private lemma quotient_curve_b2 (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point) :
    (cyclicQuotientCurve W p T).b₂ = W.b₂ := by
  simp only [cyclicQuotientCurve, WeierstrassCurve.b₂]

private lemma quotient_curve_c4 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (cyclicQuotientCurve W p T).c₄ = W.c₄ + 120 * torsionQuadraticSum W p T := by
  simp only [WeierstrassCurve.c₄, quotient_curve_b2, quotient_curve_b4]
  ring

private lemma quotient_curve_c4_shifted_sum [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (cyclicQuotientCurve W p T).c₄ =
      W.c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * shiftedXCoord W T k ^ 2 - W.c₄ / 24) := by
  rw [quotient_curve_c4, torsionQuadraticSum]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  simp only [shiftedXCoord, WeierstrassCurve.c₄]
  ring

private lemma quotient_curve_c6_shifted_sum [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (cyclicQuotientCurve W p T).c₆ = W.c₆ + ∑ k ∈ Ico 1 p,
      (30240 * shiftedXCoord W T k ^ 3 - 378 * W.c₄ * shiftedXCoord W T k - 14 * W.c₆) := by
  have h : (cyclicQuotientCurve W p T).c₆ =
      W.c₆ + ((252 * W.b₂) * torsionQuadraticSum W p T + 3024 * torsionCubicSum W p T) := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.c₆, quotient_curve_b2, quotient_curve_b4,
      quotient_curve_b6]
    ring
  rw [h, torsionQuadraticSum, torsionCubicSum, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [shiftedXCoord, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma quotient_j_eq_curve_j_of_disc [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (hp : 1 ≤ p) (hD : (cyclicQuotientCurve W p T).Δ *
      (∏ k ∈ Ico 1 p, importedTwoCubic W ((k • T).xRep 0)) ^ 2 = W.Δ ^ p) :
    torsionInvariant W p T = (cyclicQuotientCurve W p T).c₄ ^ 3 / (cyclicQuotientCurve W p T).Δ := by
  have hDeltaAux : (cyclicQuotientCurve W p T).Δ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hD
    exact pow_ne_zero p hΔ hD.symm
  have hq : torsionInvariant W p T = (W.c₄ + 120 * torsionQuadraticSum W p T) ^ 3 * normalizedTorsionProduct W p T / W.Δ :=
    rfl
  have hPowBound8 : W.Δ ^ (p - 1) * W.Δ = W.Δ ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hΨ : ∏ k ∈ Ico 1 p, importedTwoCubic W ((k • T).xRep 0) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, mul_zero] at hD
    exact pow_ne_zero p hΔ hD.symm
  rw [hq, quotient_curve_c4, normalizedTorsionProduct, mul_div_assoc, div_div, hPowBound8, ← hD]
  field_simp

private lemma abs_sub_le_add (v : AbsoluteValue L ℝ) (a b : L) : v (a - b) ≤ v a + v b := by
  rw [sub_eq_add_neg]
  exact (v.add_le _ _).trans (by rw [v.map_neg])

private lemma finite_place_sub_le_max [NumberField L] (v : FinitePlace L) (a b : L) :
    v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg]
  have h : v (-b) = v b := v.1.map_neg b
  exact (v.add_le _ _).trans (by rw [h])

private lemma natCast_le_one3 [NumberField L] (v : FinitePlace L) (n : ℕ) :
    v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma sum_le_of_forall_le [NumberField L] (v : FinitePlace L) (s : Finset ℕ) (f : ℕ → L)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ∈ s, v (f k) ≤ B) : v (∑ k ∈ s, f k) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (v.add_le _ _).trans (max_le (h a (mem_insert_self a s))
      (ih fun k hk => h k (mem_insert_of_mem hk)))

private lemma finite_place_scaled_invariant_bounds [NumberField L] (v : FinitePlace L) (p : ℕ) (ξ : ℕ → L) (c₄ c₆ : L)
    {σ : ℝ} (hσ : 0 ≤ σ) (hξ : ∀ k ∈ Ico 1 p, v (36 * (p : L) ^ 2) * v (ξ k) ≤ σ)
    (h₄ : v c₄ ≤ σ ^ 2) (h₆ : v c₆ ≤ σ ^ 3) :
    v ((36 * (p : L) ^ 2) ^ 2 * (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24))) ≤ σ ^ 2 ∧
    v ((36 * (p : L) ^ 2) ^ 3 * (c₆ + ∑ k ∈ Ico 1 p,
      (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆))) ≤ σ ^ 3 := by
  set P : L := 36 * (p : L) ^ 2 with hP
  have hP1 : v P ≤ 1 := by
    have : P = ((36 * p ^ 2 : ℕ) : L) := by rw [hP]; push_cast; ring
    rw [this]; exact natCast_le_one3 v _
  have hn : ∀ n : ℕ, v (n : L) ≤ 1 := natCast_le_one3 v
  have hz : ∀ k ∈ Ico 1 p, v (P * ξ k) ≤ σ := fun k hk => by rw [map_mul]; exact hξ k hk
  have symplecticPoly : 0 ≤ v P := by positivity
  constructor
  · have e : P ^ 2 * (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) =
        P ^ 2 * c₄ + ∑ k ∈ Ico 1 p, ((720 : ℕ) * (P * ξ k) ^ 2 - ((5 : ℕ) * P ^ 2) * c₄) := by
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [e]
    refine (v.add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc v P ^ 2 * v c₄ ≤ 1 * σ ^ 2 := by gcongr; exact pow_le_one₀ symplecticPoly hP1
        _ = σ ^ 2 := one_mul _
    · refine sum_le_of_forall_le v _ _ (by positivity) fun k hk => ?_
      refine (finite_place_sub_le_max v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]
        calc v ((720 : ℕ) : L) * v (P * ξ k) ^ 2 ≤ 1 * σ ^ 2 := by
              gcongr
              · exact hn _
              · exact hz k hk
          _ = σ ^ 2 := one_mul _
      · rw [map_mul, map_mul, map_pow]
        calc v ((5 : ℕ) : L) * v P ^ 2 * v c₄ ≤ 1 * 1 * σ ^ 2 := by
              gcongr
              · exact hn _
              · exact pow_le_one₀ symplecticPoly hP1
          _ = σ ^ 2 := by ring
  · have e : P ^ 3 * (c₆ + ∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) =
        P ^ 3 * c₆ + ∑ k ∈ Ico 1 p, ((30240 : ℕ) * (P * ξ k) ^ 3 -
          (378 : ℕ) * P ^ 2 * c₄ * (P * ξ k) - (14 : ℕ) * P ^ 3 * c₆) := by
      rw [mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [e]
    have hSigmaCube : 0 ≤ σ ^ 3 := by positivity
    refine (v.add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc v P ^ 3 * v c₆ ≤ 1 * σ ^ 3 := by gcongr; exact pow_le_one₀ symplecticPoly hP1
        _ = σ ^ 3 := one_mul _
    · refine sum_le_of_forall_le v _ _ hSigmaCube fun k hk => ?_
      refine (finite_place_sub_le_max v _ _).trans
        (max_le ((finite_place_sub_le_max v _ _).trans (max_le ?_ ?_)) ?_)
      · rw [map_mul, map_pow]
        calc v ((30240 : ℕ) : L) * v (P * ξ k) ^ 3 ≤ 1 * σ ^ 3 := by
              gcongr
              · exact hn _
              · exact hz k hk
          _ = σ ^ 3 := one_mul _
      · rw [map_mul, map_mul, map_mul, map_pow]
        calc v ((378 : ℕ) : L) * v P ^ 2 * v c₄ * v (P * ξ k) ≤ 1 * 1 * σ ^ 2 * σ := by
              gcongr
              · exact hn _
              · exact pow_le_one₀ symplecticPoly hP1
              · exact hz k hk
          _ = σ ^ 3 := by ring
      · rw [map_mul, map_mul, map_pow]
        calc v ((14 : ℕ) : L) * v P ^ 3 * v c₆ ≤ 1 * 1 * σ ^ 3 := by
              gcongr
              · exact hn _
              · exact pow_le_one₀ symplecticPoly hP1
          _ = σ ^ 3 := by ring

private lemma infinite_place_invariant_bounds (v : InfinitePlace L) (p : ℕ) (ξ : ℕ → L) (c₄ c₆ : L) {M : ℝ}
    (hM : 0 ≤ M) (hξ : ∀ k ∈ Ico 1 p, v (ξ k) ≤ M) (h₄ : v c₄ ≤ M ^ 2) (h₆ : v c₆ ≤ M ^ 3) :
    v (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) ≤ (1 + 841 * p) * M ^ 2 ∧
    v (c₆ + ∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) ≤
      (1 + 30632 * p) * M ^ 3 := by
  have hn : ∀ n : ℕ, v (n : L) = n := InfinitePlace.map_natCast v
  have hcard : ((Ico 1 p).card : ℝ) ≤ p := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le p 1
  have hNz2 : ∀ x : L, 0 ≤ v x := fun x => by positivity
  constructor
  · have hTermLe13 : ∀ k ∈ Ico 1 p, v (6 * ξ k ^ 2 - c₄ / 24) ≤ 7 * M ^ 2 := fun k hk => by
      refine (abs_sub_le_add v.1 _ _).trans ?_
      have hSix2 : v (6 : L) = 6 := by exact_mod_cast hn 6
      have hPowAux10 : v (24 : L) = 24 := by exact_mod_cast hn 24
      have : v (6 * ξ k ^ 2) = 6 * v (ξ k) ^ 2 := by rw [map_mul, map_pow, hSix2]
      have h2 : v (c₄ / 24) = v c₄ / 24 := by rw [map_div₀, hPowAux10]
      change v (6 * ξ k ^ 2) + v (c₄ / 24) ≤ _
      rw [this, h2]
      have := hξ k hk
      have : v (ξ k) ^ 2 ≤ M ^ 2 := by gcongr
      nlinarith
    have hsum : v (∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) ≤ p * (7 * M ^ 2) := by
      refine (v.1.sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ _ hTermLe13).trans ?_
      rw [nsmul_eq_mul]
      gcongr
    have hV120 : v (120 : L) = 120 := by exact_mod_cast hn 120
    calc v (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24))
        ≤ v c₄ + v (120 : L) * v (∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) := by
          rw [← map_mul]; exact v.1.add_le _ _
      _ ≤ M ^ 2 + 120 * (p * (7 * M ^ 2)) := by rw [hV120]; gcongr
      _ = (1 + 840 * p) * M ^ 2 := by ring
      _ ≤ (1 + 841 * p) * M ^ 2 := by gcongr; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · have hTermLe13 : ∀ k ∈ Ico 1 p, v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆) ≤ 30632 * M ^ 3 :=
      fun k hk => by
      have e1 : v (30240 : L) = 30240 := by exact_mod_cast hn 30240
      have e2 : v (378 : L) = 378 := by exact_mod_cast hn 378
      have e3 : v (14 : L) = 14 := by exact_mod_cast hn 14
      have h1 : v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆) ≤
          v (30240 * ξ k ^ 3) + v (378 * c₄ * ξ k) + v (14 * c₆) := by
        refine (abs_sub_le_add v.1 _ _).trans ?_
        change v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k) + v (14 * c₆) ≤ _
        have := abs_sub_le_add v.1 (30240 * ξ k ^ 3) (378 * c₄ * ξ k)
        change v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k) ≤ v (30240 * ξ k ^ 3) + v (378 * c₄ * ξ k)
          at this
        linarith
      refine h1.trans ?_
      rw [map_mul, map_pow, map_mul, map_mul, map_mul, e1, e2, e3]
      have hx := hξ k hk
      have hx0 := hNz2 (ξ k)
      have hc0 := hNz2 c₄
      have : v (ξ k) ^ 3 ≤ M ^ 3 := by gcongr
      have : v c₄ * v (ξ k) ≤ M ^ 2 * M := by gcongr
      nlinarith
    have hsum : v (∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) ≤
        p * (30632 * M ^ 3) := by
      refine (v.1.sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ _ hTermLe13).trans ?_
      rw [nsmul_eq_mul]
      gcongr
    calc v (c₆ + ∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆))
        ≤ v c₆ + v (∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) :=
          v.1.add_le _ _
      _ ≤ M ^ 3 + p * (30632 * M ^ 3) := by gcongr
      _ = (1 + 30632 * p) * M ^ 3 := by ring

private lemma mulHeight_le_of_place_bounds [NumberField L] {y x : Fin 2 → L} (hx : x ≠ 0) {D : ℝ}
    (hD : 1 ≤ D) (hAbsBound12 : ∀ v : InfinitePlace L, ∀ i, v (y i) ≤ D * ⨆ k, v (x k))
    (hnon : ∀ v : FinitePlace L, ∀ i, v (y i) ≤ ⨆ k, v (x k)) :
    mulHeight y ≤ D ^ finrank ℚ L * mulHeight x := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_mulHeight x)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hInvLe : ∀ (v : InfinitePlace L) (z : Fin 2 → L), 0 ≤ ⨆ k, v (z k) :=
    fun v z => Real.iSup_nonneg fun k => v.1.nonneg _
  have hFinite5 : ∀ (v : FinitePlace L) (z : Fin 2 → L), 0 ≤ ⨆ k, v (z k) :=
    fun v z => Real.iSup_nonneg fun k => v.1.nonneg _
  rw [NumberField.mulHeight_eq hy, NumberField.mulHeight_eq hx, ← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => hFinite5 v y)
    (mul_nonneg (pow_nonneg hD0 _) (prod_nonneg fun v _ => pow_nonneg (hInvLe v x) _))
  · rw [← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (hInvLe v y) _) fun v _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hInvLe v y) (Real.iSup_le (hAbsBound12 v) (mul_nonneg hD0 (hInvLe v x))) _
  · exact finprod_le_finprod₀ (ArithmeticCore.HeightUnderFieldExtension.nonarch_mulSupport_finite hy)
      (fun v => hFinite5 v y) (ArithmeticCore.HeightUnderFieldExtension.nonarch_mulSupport_finite hx)
      fun v => Real.iSup_le (hnon v) (hFinite5 v x)

private lemma max_le_pair_abs_sup (v : AbsoluteValue L ℝ) (a b : L) :
    max (v a) (v b) ≤ ⨆ k, v (![a, b] k) :=
  max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp))

private lemma le_sq_and_cube_of_max_eq {a b S σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 ≤ σ) (h6 : σ ^ 6 = S)
    (hS : max (a ^ 3) (b ^ 2) = S) : a ≤ σ ^ 2 ∧ b ≤ σ ^ 3 := by
  constructor
  · refine (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul, h6, ← hS]
    exact le_max_left _ _
  · refine (pow_le_pow_iff_left₀ hb (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul, h6, ← hS]
    exact le_max_right _ _

private lemma exists_nonneg_sixth_root {S : ℝ} (hS : 0 ≤ S) : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 6 = S :=
  ⟨S ^ ((6 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hS _, Real.rpow_inv_natCast_pow hS (by norm_num)⟩

private lemma infinite_place_quotient_pair_bounds [NumberField L] (supportFiberLimit : infinitePlaceTorsionXBound)
    (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h5 : 5 ≤ p) (hT : addOrderOf T = p) (v : InfinitePlace L) :
    v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).c₄ ^ 3) ≤
        1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2) ∧
      v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).Δ) ≤
        1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2) := by
  have hOneLePReal : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  obtain ⟨S, hS⟩ : ∃ S, max (v W.c₄ ^ 3) (v W.c₆ ^ 2) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ le_max_of_le_left (pow_nonneg (v.1.nonneg _) _)
  obtain ⟨σ, hSigma, hSigmaBound4⟩ := exists_nonneg_sixth_root hS0
  obtain ⟨h4, h6⟩ := le_sq_and_cube_of_max_eq (v.1.nonneg W.c₄) (v.1.nonneg W.c₆) hSigma hSigmaBound4 hS
  obtain ⟨M, hM⟩ : ∃ M, M = (p : ℝ) ^ 2 * σ := ⟨_, rfl⟩
  have hMBound : 0 ≤ M := by rw [hM]; positivity
  have hGIter : M ^ 6 = (p : ℝ) ^ 12 * S := by rw [hM, ← hSigmaBound4]; ring
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hOneLePReal
  have hSigmaLeM : σ ≤ M := by rw [hM]; nlinarith
  have hξ : ∀ k ∈ Ico 1 p, v (shiftedXCoord W T k) ≤ M := fun k hk => by
    have h := supportFiberLimit L W p T hΔ hp h5 hT k hk v
    refine (pow_le_pow_iff_left₀ (v.1.nonneg _) hMBound (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hGIter, ← hS]
    exact h
  have hC4Le2 : v W.c₄ ≤ M ^ 2 := h4.trans (by gcongr)
  have hC6Le : v W.c₆ ≤ M ^ 3 := h6.trans (by gcongr)
  obtain ⟨first_construction_cost_le_size, hFirstBound⟩ := infinite_place_invariant_bounds v p (shiftedXCoord W T) W.c₄ W.c₆ hMBound hξ hC4Le2 hC6Le
  rw [← quotient_curve_c4_shifted_sum] at first_construction_cost_le_size
  rw [← quotient_curve_c6_shifted_sum] at hFirstBound
  have symplecticPoly : v (36 * (p : L) ^ 2) = 36 * (p : ℝ) ^ 2 := by
    rw [show (36 * (p : L) ^ 2) = ((36 * p ^ 2 : ℕ) : L) by push_cast; ring,
      InfinitePlace.map_natCast]
    push_cast; ring
  have h1728 : v (1728 : L) = 1728 := by exact_mod_cast InfinitePlace.map_natCast v 1728
  have hCFourEq : v (cyclicQuotientCurve W p T).c₄ ^ 3 ≤ 842 ^ 3 * (p : ℝ) ^ 15 * S := by
    calc v (cyclicQuotientCurve W p T).c₄ ^ 3 ≤ ((842 * p) * M ^ 2) ^ 3 := by
          gcongr
          exact first_construction_cost_le_size.trans (by gcongr; linarith)
      _ = 842 ^ 3 * (p : ℝ) ^ 3 * M ^ 6 := by ring
      _ = 842 ^ 3 * (p : ℝ) ^ 15 * S := by rw [hGIter]; ring
  have hCSixEq : v (cyclicQuotientCurve W p T).c₆ ^ 2 ≤ 30633 ^ 2 * (p : ℝ) ^ 15 * S := by
    calc v (cyclicQuotientCurve W p T).c₆ ^ 2 ≤ ((30633 * p) * M ^ 3) ^ 2 := by
          gcongr
          exact hFirstBound.trans (by gcongr; linarith)
      _ = 30633 ^ 2 * (p : ℝ) ^ 2 * M ^ 6 := by ring
      _ = 30633 ^ 2 * (p : ℝ) ^ 14 * S := by rw [hGIter]; ring
      _ ≤ 30633 ^ 2 * (p : ℝ) ^ 15 * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hOneLePReal (by norm_num : 14 ≤ 15)) (by norm_num)) hS0
  have hpS : (0 : ℝ) ≤ (p : ℝ) ^ 27 * S := mul_nonneg (pow_nonneg (Nat.cast_nonneg p) 27) hS0
  rw [hS]
  constructor
  · rw [map_mul, map_mul, map_pow, map_pow, symplecticPoly, h1728]
    calc 1728 * (36 * (p : ℝ) ^ 2) ^ 6 * v (cyclicQuotientCurve W p T).c₄ ^ 3
        ≤ 1728 * (36 * (p : ℝ) ^ 2) ^ 6 * (842 ^ 3 * (p : ℝ) ^ 15 * S) := by gcongr
      _ = 1728 * 36 ^ 6 * 842 ^ 3 * ((p : ℝ) ^ 27 * S) := by ring
      _ ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * S := by nlinarith
  · have e : 1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).Δ =
        (36 * (p : L) ^ 2) ^ 6 * ((cyclicQuotientCurve W p T).c₄ ^ 3 - (cyclicQuotientCurve W p T).c₆ ^ 2) := by
      rw [← (cyclicQuotientCurve W p T).c_relation]; ring
    have hsub := abs_sub_le_add v.1 ((cyclicQuotientCurve W p T).c₄ ^ 3) ((cyclicQuotientCurve W p T).c₆ ^ 2)
    rw [map_pow, map_pow] at hsub
    rw [e, map_mul, map_pow, symplecticPoly]
    calc (36 * (p : ℝ) ^ 2) ^ 6 * v ((cyclicQuotientCurve W p T).c₄ ^ 3 - (cyclicQuotientCurve W p T).c₆ ^ 2)
        ≤ (36 * (p : ℝ) ^ 2) ^ 6 * (842 ^ 3 * (p : ℝ) ^ 15 * S +
            30633 ^ 2 * (p : ℝ) ^ 15 * S) := by
          gcongr
          exact hsub.trans (add_le_add hCFourEq hCSixEq)
      _ = 36 ^ 6 * (842 ^ 3 + 30633 ^ 2) * ((p : ℝ) ^ 27 * S) := by ring
      _ ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * S := by nlinarith

private lemma finite_place_quotient_pair_bounds [NumberField L] (truncatedSupportFiber : finitePlaceTorsionXBound)
    (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h5 : 5 ≤ p) (hT : addOrderOf T = p) (v : FinitePlace L) :
    v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).c₄ ^ 3) ≤
        max (v W.c₄ ^ 3) (v W.c₆ ^ 2) ∧
      v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).Δ) ≤
        max (v W.c₄ ^ 3) (v W.c₆ ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S, max (v W.c₄ ^ 3) (v W.c₆ ^ 2) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ le_max_of_le_left (pow_nonneg (v.1.nonneg _) _)
  obtain ⟨σ, hSigma, hSigmaBound4⟩ := exists_nonneg_sixth_root hS0
  obtain ⟨h4, h6⟩ := le_sq_and_cube_of_max_eq (v.1.nonneg W.c₄) (v.1.nonneg W.c₆) hSigma hSigmaBound4 hS
  have hξ : ∀ k ∈ Ico 1 p, v (36 * (p : L) ^ 2) * v (shiftedXCoord W T k) ≤ σ := fun k hk => by
    have h := truncatedSupportFiber L W p T hΔ hp h5 hT k hk v
    refine (pow_le_pow_iff_left₀ (by positivity) hSigma (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hSigmaBound4, ← hS]
    exact h
  obtain ⟨first_construction_cost_le_size, hFirstBound⟩ := finite_place_scaled_invariant_bounds v p (shiftedXCoord W T) W.c₄ W.c₆ hSigma hξ h4 h6
  rw [← quotient_curve_c4_shifted_sum] at first_construction_cost_le_size
  rw [← quotient_curve_c6_shifted_sum] at hFirstBound
  set P : L := 36 * (p : L) ^ 2 with hP
  rw [hS]
  constructor
  · have e : 1728 * P ^ 6 * (cyclicQuotientCurve W p T).c₄ ^ 3 =
        ((1728 : ℕ) : L) * (P ^ 2 * (cyclicQuotientCurve W p T).c₄) ^ 3 := by push_cast; ring
    rw [e, map_mul, map_pow]
    calc v ((1728 : ℕ) : L) * v (P ^ 2 * (cyclicQuotientCurve W p T).c₄) ^ 3 ≤ 1 * (σ ^ 2) ^ 3 := by
          gcongr
          exact natCast_le_one3 v _
      _ = S := by rw [← hSigmaBound4]; ring
  · have e : 1728 * P ^ 6 * (cyclicQuotientCurve W p T).Δ =
        (P ^ 2 * (cyclicQuotientCurve W p T).c₄) ^ 3 - (P ^ 3 * (cyclicQuotientCurve W p T).c₆) ^ 2 := by
      rw [mul_assoc, mul_comm (P ^ 6), ← mul_assoc, (cyclicQuotientCurve W p T).c_relation]; ring
    rw [e]
    refine (finite_place_sub_le_max v _ _).trans (max_le ?_ ?_)
    · rw [map_pow]
      calc v (P ^ 2 * (cyclicQuotientCurve W p T).c₄) ^ 3 ≤ (σ ^ 2) ^ 3 := by gcongr
        _ = S := by rw [← hSigmaBound4]; ring
    · rw [map_pow]
      calc v (P ^ 3 * (cyclicQuotientCurve W p T).c₆) ^ 2 ≤ (σ ^ 3) ^ 2 := by gcongr
        _ = S := by rw [← hSigmaBound4]; ring

private lemma invariant_pair_height_le_j_height [NumberField L] (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) :
    mulHeight ![W.c₄ ^ 3, W.c₆ ^ 2] ≤ 1729 ^ finrank ℚ L * mulHeight₁ (jInv2 W) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have hxj : ![W.c₄ ^ 3, W.c₆ ^ 2] = W.Δ • ![jInv2 W, jInv2 W - 1728] := by
    ext i
    fin_cases i
    · simp [jInv2]; field_simp
    · simp [jInv2]; field_simp; linear_combination hrel
  rw [hxj, mulHeight_smul_eq_mulHeight _ hΔ, mulHeight₁_eq_mulHeight]
  refine mulHeight_le_of_place_bounds (by simp) (by norm_num) ?_ ?_
  · intro v i
    have hs := max_le_pair_abs_sup v.1 (jInv2 W) 1
    rw [map_one] at hs
    have hsj : v (jInv2 W) ≤ ⨆ k, v (![jInv2 W, 1] k) := (le_max_left _ _).trans hs
    have hs1 : 1 ≤ ⨆ k, v (![jInv2 W, 1] k) := (le_max_right _ _).trans hs
    have hj0 : 0 ≤ v (jInv2 W) := v.1.nonneg _
    fin_cases i
    · change v (jInv2 W) ≤ 1729 * ⨆ k, v (![jInv2 W, 1] k)
      linarith
    · change v (jInv2 W - 1728) ≤ 1729 * ⨆ k, v (![jInv2 W, 1] k)
      have h1728 : v (1728 : L) = 1728 := by exact_mod_cast InfinitePlace.map_natCast v 1728
      have h := abs_sub_le_add v.1 (jInv2 W) 1728
      change v (jInv2 W - 1728) ≤ v (jInv2 W) + v (1728 : L) at h
      rw [h1728] at h
      linarith
  · intro v i
    have hs := max_le_pair_abs_sup v.1 (jInv2 W) 1
    rw [map_one] at hs
    have hsj : v (jInv2 W) ≤ ⨆ k, v (![jInv2 W, 1] k) := (le_max_left _ _).trans hs
    have hs1 : 1 ≤ ⨆ k, v (![jInv2 W, 1] k) := (le_max_right _ _).trans hs
    fin_cases i
    · exact hsj
    · change v (jInv2 W - 1728) ≤ ⨆ k, v (![jInv2 W, 1] k)
      refine (finite_place_sub_le_max v _ _).trans (max_le hsj ?_)
      have h : v ((1728 : ℕ) : L) ≤ 1 := natCast_le_one3 v _
      push_cast at h
      exact h.trans hs1

private lemma numeric_bound_le_five_pow : (1728 * 1729 * 36 ^ 6 * 10 ^ 9 : ℝ) ≤ 5 ^ 73 := by norm_num

private lemma log_quotient_factor_le {p : ℕ} (h5 : 5 ≤ p) :
    Real.log (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) ≤ 100 * Real.log p := by
  have hpAux3 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  rw [show (100 : ℝ) * Real.log p = Real.log ((p : ℝ) ^ 100) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by positivity) ?_
  have hErrorSeventyThree : (5 : ℝ) ^ 73 ≤ (p : ℝ) ^ 73 := pow_le_pow_left₀ (by norm_num) hpAux3 _
  have : (0 : ℝ) < (p : ℝ) ^ 27 := by positivity
  calc 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729
      = (1728 * 1729 * 36 ^ 6 * 10 ^ 9) * (p : ℝ) ^ 27 := by ring
    _ ≤ (p : ℝ) ^ 73 * (p : ℝ) ^ 27 := by gcongr; exact numeric_bound_le_five_pow.trans hErrorSeventyThree
    _ = (p : ℝ) ^ 100 := by ring

public theorem quotient_j_height_of_local_bounds : torsionHeightBoundOfLocalEstimates := by
  intro hDegBound6 supportFiberLimit truncatedSupportFiber L _ _ W p T hΔ hp h5 hT
  have hD := hDegBound6 L W p T hΔ hp h5 hT
  have hIndexJ := quotient_j_eq_curve_j_of_disc W p T hΔ (by omega) hD
  have hc0 : (1728 * (36 * (p : L) ^ 2) ^ 6 : L) ≠ 0 := by
    have : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ this)))
  have hx0 : ![W.c₄ ^ 3, W.c₆ ^ 2] ≠ 0 := by
    intro h
    have h0 : W.c₄ ^ 3 = 0 := by simpa using congrFun h 0
    have h1 : W.c₆ ^ 2 = 0 := by simpa using congrFun h 1
    apply hΔ
    have : (1728 : L) * W.Δ = 0 := by rw [W.c_relation, h0, h1, sub_zero]
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hD1 : (1 : ℝ) ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 27 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    nlinarith
  have key : mulHeight ((1728 * (36 * (p : L) ^ 2) ^ 6 : L) •
      ![(cyclicQuotientCurve W p T).c₄ ^ 3, (cyclicQuotientCurve W p T).Δ]) ≤
      (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27) ^ finrank ℚ L * mulHeight ![W.c₄ ^ 3, W.c₆ ^ 2] := by
    refine mulHeight_le_of_place_bounds hx0 hD1 (fun v i => ?_) (fun v i => ?_)
    · obtain ⟨b1, b2⟩ := infinite_place_quotient_pair_bounds supportFiberLimit W p T hΔ hp h5 hT v
      have hs := max_le_pair_abs_sup v.1 (W.c₄ ^ 3) (W.c₆ ^ 2)
      rw [map_pow, map_pow] at hs
      have hD0 : (0 : ℝ) ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 := by positivity
      fin_cases i
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).c₄ ^ 3) ≤ _
        exact b1.trans (mul_le_mul_of_nonneg_left hs hD0)
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).Δ) ≤ _
        exact b2.trans (mul_le_mul_of_nonneg_left hs hD0)
    · obtain ⟨b1, b2⟩ := finite_place_quotient_pair_bounds truncatedSupportFiber W p T hΔ hp h5 hT v
      have hs := max_le_pair_abs_sup v.1 (W.c₄ ^ 3) (W.c₆ ^ 2)
      rw [map_pow, map_pow] at hs
      fin_cases i
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).c₄ ^ 3) ≤ _
        exact b1.trans hs
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (cyclicQuotientCurve W p T).Δ) ≤ _
        exact b2.trans hs
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hmul : mulHeight₁ (torsionInvariant W p T) ≤
      (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) ^ finrank ℚ L * mulHeight₁ (jInv2 W) := by
    have e1 : mulHeight₁ (torsionInvariant W p T) = mulHeight ((1728 * (36 * (p : L) ^ 2) ^ 6 : L) •
        ![(cyclicQuotientCurve W p T).c₄ ^ 3, (cyclicQuotientCurve W p T).Δ]) := by
      rw [hIndexJ, mulHeight₁_div_eq_mulHeight, mulHeight_smul_eq_mulHeight _ hc0]
    rw [e1]
    calc _ ≤ _ := key
      _ ≤ (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27) ^ finrank ℚ L *
            (1729 ^ finrank ℚ L * mulHeight₁ (jInv2 W)) := by
          gcongr
          exact invariant_pair_height_le_j_height W hΔ
      _ = _ := by rw [mul_pow (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27) 1729]; ring
  have hlog : logHeight₁ (torsionInvariant W p T) ≤
      finrank ℚ L * Real.log (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) +
        logHeight₁ (jInv2 W) := by
    have hpos : 0 < (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) ^ finrank ℚ L := by positivity
    rw [logHeight₁, logHeight₁, ← Real.log_pow, ← Real.log_mul hpos.ne' (mulHeight₁_pos _).ne']
    exact Real.log_le_log (mulHeight₁_pos _) hmul
  have hconst := log_quotient_factor_le h5
  unfold ht
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

end ArithmeticResults
