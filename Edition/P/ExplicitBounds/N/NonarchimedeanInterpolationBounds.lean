/- Reading edition
Studies polynomials with coefficients of absolute value at most one under a nonarchimedean
absolute value, especially Lagrange-type numerators ∑ γ_b ∏_{a≠b}(X − z_a), and proves a
lower bound on interpolation weights.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates

section

noncomputable section

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation

namespace weightLowerBound

open Polynomial

variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

def HasIntegralCoefficients (p : F[X]) : Prop := ∀ n, w (p.coeff n) ≤ 1

variable {w}

theorem val_sum_le_log_card (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, w (f i) ≤ x) : w (∑ i ∈ s, f i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans (sup_le (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem nonarchimedean_sum_lt (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, w (f i) < x) : w (∑ i ∈ s, f i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans_lt (sup_lt_iff.2 ⟨h c (Finset.mem_insert_self c s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩)

theorem scheme_sub_le_sum_pair (hw : IsNonarchimedean w) (x y : F) : w (x - y) ≤ w x ⊔ w y := by
  have h := hw x (-y)
  rwa [← sub_eq_add_neg, w.map_neg] at h

theorem abs_prod_le_one {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) h

theorem abs_prod_sub_prod_le (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (x y : ι → F) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ i ∈ s, w (x i) ≤ 1) (hy : ∀ i ∈ s, w (y i) ≤ 1)
    (hxy : ∀ i ∈ s, w (x i - y i) ≤ e) : w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert c s hc ih =>
    have hs : ∀ i ∈ s, i ∈ insert c s := fun i hi => Finset.mem_insert_of_mem hi
    have hc' := Finset.mem_insert_self c s
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    have key : x c * ∏ i ∈ s, x i - y c * ∏ i ∈ s, y i =
        x c * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x c - y c) * ∏ i ∈ s, y i := by ring
    rw [key]
    refine (hw _ _).trans (sup_le ?_ ?_)
    · rw [map_mul]
      calc w (x c) * w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ 1 * e :=
            mul_le_mul (hx c hc') (ih (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
              (fun i hi => hxy i (hs i hi))) (w.nonneg _) zero_le_one
        _ = e := one_mul e
    · rw [map_mul]
      calc w (x c - y c) * w (∏ i ∈ s, y i) ≤ e * 1 :=
            mul_le_mul (hxy c hc') (abs_prod_le_one s y fun i hi => hy i (hs i hi)) (w.nonneg _) he
        _ = e := mul_one e

theorem HasIntegralCoefficients.mul (hw : IsNonarchimedean w) {p r : F[X]} (hp : HasIntegralCoefficients w p)
    (hr : HasIntegralCoefficients w r) : HasIntegralCoefficients w (p * r) := by
  intro n
  rw [coeff_mul]
  refine val_sum_le_log_card hw _ _ zero_le_one fun x _ => ?_
  rw [map_mul]
  calc w (p.coeff x.1) * w (r.coeff x.2) ≤ 1 * 1 :=
        mul_le_mul (hp _) (hr _) (w.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem HasIntegralCoefficients.sub2 (hw : IsNonarchimedean w) {p r : F[X]} (hp : HasIntegralCoefficients w p)
    (hr : HasIntegralCoefficients w r) : HasIntegralCoefficients w (p - r) := fun n => by
  rw [coeff_sub]
  exact (scheme_sub_le_sum_pair hw _ _).trans (sup_le (hp n) (hr n))

theorem integralAt_C {c : F} (hc : w c ≤ 1) : HasIntegralCoefficients w (C c) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem integralAt_X : HasIntegralCoefficients w (X : F[X]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

theorem integralAt_prod_X_sub_C (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (z : ι → F)
    (hz : ∀ a, w (z a) ≤ 1) : HasIntegralCoefficients w (∏ a ∈ s, (X - C (z a))) := by
  refine Finset.prod_induction _ (HasIntegralCoefficients w) (fun p r hp hr => hp.mul hw hr) ?_
    fun a _ => integralAt_X.sub2 hw (integralAt_C (hz a))
  rw [← C_1]
  exact integralAt_C (by simp)

variable {d : ℕ}

def lagrangeNumerator (z γ : Fin d → F) : F[X] := ∑ b, C (γ b) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))

theorem constraintCoeff_eq_neg_coeff (z γ : Fin d → F) (i : Fin d) : Interpolation.coefficientVariation z γ i =
    -(lagrangeNumerator z γ).coeff i := by
  unfold Interpolation.coefficientVariation lagrangeNumerator
  rw [coeff_neg]

theorem natDegree_prod_erase (z : Fin d → F) (b : Fin d) :
    (∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree = d - 1 := by
  rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)]
  simp [Finset.card_erase_of_mem]

theorem lagrangeNumerator_coeff_top (z γ : Fin d → F) : (lagrangeNumerator z γ).coeff (d - 1) = ∑ b, γ b := by
  rw [lagrangeNumerator, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, ← natDegree_prod_erase z b,
    (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)).coeff_natDegree, mul_one]

theorem lagrangeNumerator_coeff_eq_zero (z γ : Fin d → F) {n : ℕ} (hn : d ≤ n) :
    (lagrangeNumerator z γ).coeff n = 0 := by
  rw [lagrangeNumerator, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := b.pos
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [natDegree_prod_erase]; omega), mul_zero]

theorem integralAt_lagrangeNumerator {z γ : Fin d → F} (h : ∀ i, w (Interpolation.coefficientVariation z γ i) ≤ 1) :
    HasIntegralCoefficients w (lagrangeNumerator z γ) := fun n => by
  by_cases hn : n < d
  · have := h ⟨n, hn⟩
    rwa [constraintCoeff_eq_neg_coeff, w.map_neg] at this
  · rw [lagrangeNumerator_coeff_eq_zero z γ (not_lt.1 hn)]
    simp

theorem lagrangeNumerator_mul_shift (z γ : Fin d → F) (c : F) :
    lagrangeNumerator z (fun b => γ b * (z b - c)) =
      (X - C c) * lagrangeNumerator z γ - C (∑ b, γ b) * ∏ a, (X - C (z a)) := by
  simp only [lagrangeNumerator, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [map_mul, map_sub]
  ring

def weightedDifferenceProduct (z β : Fin d → F) (U : Finset (Fin d)) (b : Fin d) : F := β b * ∏ c ∈ U, (z b - z c)

theorem integralAt_lagrangeNumerator_supplement (hw : IsNonarchimedean w) {z β : Fin d → F} (hz : ∀ a, w (z a) ≤ 1)
    (hβ : HasIntegralCoefficients w (lagrangeNumerator z β)) (U : Finset (Fin d)) :
    HasIntegralCoefficients w (lagrangeNumerator z (weightedDifferenceProduct z β U)) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : weightedDifferenceProduct z β ∅ = β := funext fun b => by simp [weightedDifferenceProduct]
    rw [e]
    exact hβ
  | insert c U hc ih =>
    have e : weightedDifferenceProduct z β (insert c U) = fun b => weightedDifferenceProduct z β U b * (z b - z c) := by
      funext b
      simp only [weightedDifferenceProduct, Finset.prod_insert hc]
      ring
    rw [e, lagrangeNumerator_mul_shift, ← lagrangeNumerator_coeff_top]
    exact ((integralAt_X.sub2 hw (integralAt_C (hz c))).mul hw ih).sub2 hw
      ((integralAt_C (ih _)).mul hw (integralAt_prod_X_sub_C hw _ z hz))

theorem le_abs_add_of_lt (hw : IsNonarchimedean w) {x y : F} {m : ℝ} (hx : w x = m) (hy : w y < m) :
    m ≤ w (x + y) := by
  have h := hw (x + y) (-y)
  rw [add_neg_cancel_right, w.map_neg, hx] at h
  rcases le_sup_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 hy)

end weightLowerBound

open weightLowerBound in
theorem weight_lower_bound_holds : Interpolation.weightLowerBound := by
  intro F _ w d q z β hw hq hn hz hs hβ a
  by_contra hlt
  have hM : q ≤ w (β a) := not_lt.1 hlt
  have hQPos : 0 < q := one_pos.trans hq
  have hWBetaPos : 0 < w (β a) := hQPos.trans_le hM
  set U := Finset.univ.filter (fun c => ¬ w (z c - z a) < 1) with hU
  set N := Finset.univ.filter (fun b => w (z b - z a) < 1) with hN
  have hint : w (∑ b, weightedDifferenceProduct z β U b) ≤ 1 := by
    rw [← lagrangeNumerator_coeff_top]
    exact integralAt_lagrangeNumerator_supplement hw hz (integralAt_lagrangeNumerator hs) U _
  have hsupp : ∑ b, weightedDifferenceProduct z β U b = ∑ b ∈ N, weightedDifferenceProduct z β U b := by
    rw [hN, Finset.sum_filter_of_ne]
    intro b _ hb
    by_contra hb'
    exact hb (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩) (sub_self _)))
  have hfac : w (∏ c ∈ U, (z a - z c)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : ¬ w (z c - z a) < 1 := (Finset.mem_filter.1 hc).2
    refine le_antisymm ((scheme_sub_le_sum_pair hw _ _).trans (sup_le (hz a) (hz c))) ?_
    rw [w.map_sub]
    exact not_lt.1 hc'
  have hTermSmall : ∀ b ∈ N, w (weightedDifferenceProduct z β U b - β a * ∏ c ∈ U, (z a - z c)) < w (β a) := by
    intro b hb
    have hb' : w (z b - z a) < 1 := (Finset.mem_filter.1 hb).2
    have split : weightedDifferenceProduct z β U b - β a * ∏ c ∈ U, (z a - z c) =
        (β b - β a) * ∏ c ∈ U, (z b - z c) +
          β a * (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) := by
      simp only [weightedDifferenceProduct]
      ring
    rw [split]
    refine (hw _ _).trans_lt (sup_lt_iff.2 ⟨?_, ?_⟩)
    · rw [map_mul]
      calc w (β b - β a) * w (∏ c ∈ U, (z b - z c)) ≤ w (β b - β a) * 1 :=
            mul_le_mul_of_nonneg_left (abs_prod_le_one _ _ fun c _ =>
              (scheme_sub_le_sum_pair hw _ _).trans (sup_le (hz b) (hz c))) (w.nonneg _)
        _ = w (β b - β a) := mul_one _
        _ ≤ q * w (z b - z a) := hβ b a
        _ < q := mul_lt_of_lt_one_right hQPos hb'
        _ ≤ w (β a) := hM
    · rw [map_mul]
      have hd : w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (z b - z a) :=
        abs_prod_sub_prod_le hw U _ _ (w.nonneg _)
          (fun c _ => (scheme_sub_le_sum_pair hw _ _).trans (sup_le (hz b) (hz c)))
          (fun c _ => (scheme_sub_le_sum_pair hw _ _).trans (sup_le (hz a) (hz c)))
          (fun c _ => by rw [sub_sub_sub_cancel_right])
      calc w (β a) * w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (β a) * w (z b - z a) :=
            mul_le_mul_of_nonneg_left hd (w.nonneg _)
        _ < w (β a) * 1 := mul_lt_mul_of_pos_left hb' hWBetaPos
        _ = w (β a) := mul_one _
  have haN : a ∈ N := by simp [hN]
  have hcard : w (N.card : F) = 1 :=
    hn _ (Finset.card_pos.2 ⟨a, haN⟩) ((Finset.card_filter_le _ _).trans (by simp))
  have hsplit : ∑ b ∈ N, weightedDifferenceProduct z β U b = (N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (weightedDifferenceProduct z β U b - β a * ∏ c ∈ U, (z a - z c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hWBetaLe : w (β a) ≤ w (∑ b, weightedDifferenceProduct z β U b) := by
    rw [hsupp, hsplit]
    refine le_abs_add_of_lt hw ?_ (nonarchimedean_sum_lt hw _ _ hWBetaPos hTermSmall)
    rw [map_mul, map_mul, hcard, hfac, one_mul, mul_one]
  linarith

end ArithBounds.CountingFieldsBounds2.Interpolation
