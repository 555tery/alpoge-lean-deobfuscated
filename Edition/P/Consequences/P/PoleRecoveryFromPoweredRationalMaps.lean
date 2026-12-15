/- Reading edition
Factors denominators by pole multiplicity and proves that equality of scaled positive
powers forces inclusion of poles whose grouped coefficients do not both vanish.
-/

module
public import P.Consequences.P.PartialFractionPolynomialDegrees

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem linear_not_dvd_den_of_absent {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι} {r : k}
    (hr : ∀ u ∈ s, a u ≠ r) : ¬ (X - C r) ∣ partialFractionDenominator a s := by
  rw [dvd_iff_isRoot, IsRoot, partialFractionDenominator, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun u hu ↦ ?_
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 (hr u hu).symm)

private theorem den_factor_at_pole {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) (r : k) :
    partialFractionDenominator a s = (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card) *
      partialFractionDenominator a (s.filter (fun u ↦ ¬ a u = r)) := by
  rw [partialFractionDenominator, partialFractionDenominator, ← Finset.prod_filter_mul_prod_filter_not s (fun u ↦ a u = r)]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ ↦ (X - C r) ^ 2)
    (fun u hu ↦ by rw [(Finset.mem_filter.1 hu).2]), Finset.prod_const, ← pow_mul]

private theorem erase_product_factor_at_pole {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι} {r : k}
    {t : ι} (ht : t ∈ s) (hat : a t = r) :
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2 = (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card - 2) *
      partialFractionDenominator a (s.filter (fun u ↦ ¬ a u = r)) := by
  have hn : 1 ≤ (s.filter (fun u ↦ a u = r)).card :=
    Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hat⟩⟩
  have h : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2) * (X - C (a t)) ^ 2 = partialFractionDenominator a s :=
    Finset.prod_erase_mul s (fun u ↦ (X - C (a u)) ^ 2) ht
  rw [den_factor_at_pole a s r, hat] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero r)) ?_
  rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]

private theorem pole_pow_dvd_erase_of_ne {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι}
    {r : k} {t : ι} (ht : t ∈ s) (hat : a t ≠ r) :
    (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card) ∣ ∏ u ∈ s.erase t, (X - C (a u)) ^ 2 := by
  refine (prime_X_sub_C r).pow_dvd_of_dvd_mul_right _ (b := (X - C (a t)) ^ 2) ?_ ?_
  · rw [dvd_iff_isRoot, IsRoot]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hat))
  · have h : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2) * (X - C (a t)) ^ 2 = partialFractionDenominator a s :=
      Finset.prod_erase_mul s (fun u ↦ (X - C (a u)) ^ 2) ht
    rw [h, den_factor_at_pole a s r]
    exact dvd_mul_right _ _

private theorem full_pole_pow_not_dvd_num {ι k : Type*} [Field k] {a c d : ι → k} {s : Finset ι}
    {t : ι} (ht : t ∈ s)
    (hUpperEstimate : (∑ u ∈ s.filter (fun u ↦ a u = a t), c u) ≠ 0 ∨
      (∑ u ∈ s.filter (fun u ↦ a u = a t), d u) ≠ 0) :
    ¬ (X - C (a t)) ^ (2 * (s.filter (fun u ↦ a u = a t)).card) ∣ partialFractionNumerator a c d s := by
  set r := a t with hr
  set F := s.filter (fun u ↦ a u = r) with hF
  set G := partialFractionDenominator a (s.filter (fun u ↦ ¬ a u = r)) with hG
  set Y : k[X] := X - C r with hY
  have hn : 1 ≤ F.card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  have hY7 : ¬ Y ∣ G := linear_not_dvd_den_of_absent fun u hu ↦ (Finset.mem_filter.1 hu).2
  have hFiberSum : ∑ u ∈ F, (C (c u) + C (d u) * (X - C (a u))) * ∏ v ∈ s.erase u, (X - C (a v)) ^ 2 =
      Y ^ (2 * F.card - 2) * ((C (∑ u ∈ F, c u) + C (∑ u ∈ F, d u) * Y) * G) := by
    rw [Finset.sum_congr rfl (g := fun u ↦ Y ^ (2 * F.card - 2) * ((C (c u) + C (d u) * Y) * G))
      (fun u hu ↦ by
        obtain ⟨hus, hau⟩ := Finset.mem_filter.1 hu
        rw [erase_product_factor_at_pole hus hau, hau]
        ring),
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, map_sum, map_sum]
  have hRest : Y ^ (2 * F.card) ∣ X * partialFractionDenominator a s + ∑ u ∈ s.filter (fun u ↦ ¬ a u = r),
      (C (c u) + C (d u) * (X - C (a u))) * ∏ v ∈ s.erase u, (X - C (a v)) ^ 2 := by
    refine dvd_add ?_ (Finset.dvd_sum fun u hu ↦ ?_)
    · rw [den_factor_at_pole a s r]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
    · obtain ⟨hus, hau⟩ := Finset.mem_filter.1 hu
      exact Dvd.dvd.mul_left (pole_pow_dvd_erase_of_ne hus hau) _
  intro hN
  rw [partialFractionNumerator, ← Finset.sum_filter_add_sum_filter_not s (fun u ↦ a u = r), ← hF, hFiberSum,
    ← add_assoc, add_right_comm] at hN
  replace hN := (dvd_add_right hRest).1 hN
  have hsplit : Y ^ (2 * F.card) = Y ^ (2 * F.card - 2) * Y ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero r))] at hN
  have h2 := (prime_X_sub_C r).pow_dvd_of_dvd_mul_right 2 hY7 hN
  have hc : ∑ u ∈ F, c u = 0 := by
    have h1 := (dvd_iff_isRoot.1 ((dvd_pow_self Y two_ne_zero).trans h2))
    simpa [IsRoot, hY, eval_finsetSum] using h1
  rw [hc, map_zero, zero_add, pow_two, mul_comm (C _)] at h2
  have hd : ∑ u ∈ F, d u = 0 := by
    have h1 := dvd_iff_isRoot.1 ((mul_dvd_mul_iff_left (X_sub_C_ne_zero r)).1 h2)
    simpa [IsRoot, eval_finsetSum] using h1
  exact hUpperEstimate.elim (· hc) (· hd)

theorem pole_inclusion_of_power_identity {ι k : Type*} [Field k] {a c d : ι → k}
    {s₁ s₂ : Finset ι} {e : ℕ} (he : 0 < e) {l m : k} (hl : l ≠ 0)
    (h : C l * partialFractionNumerator a c d s₁ ^ e * partialFractionDenominator a s₂ ^ e =
        C m * partialFractionNumerator a c d s₂ ^ e * partialFractionDenominator a s₁ ^ e)
    (hUpperEstimate : ∀ t ∈ s₁, (∑ u ∈ s₁.filter (fun u ↦ a u = a t), c u) ≠ 0 ∨
      (∑ u ∈ s₁.filter (fun u ↦ a u = a t), d u) ≠ 0) :
    ∀ t ∈ s₁, ∃ u ∈ s₂, a u = a t := by
  intro t ht
  by_contra hno
  push Not at hno
  have hp := prime_X_sub_C (a t)
  set n := (s₁.filter (fun u ↦ a u = a t)).card
  have hDBound : ((X - C (a t)) ^ (2 * n)) ^ e ∣ partialFractionDenominator a s₁ ^ e := by
    rw [den_factor_at_pole a s₁ (a t)]
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) e
  have hL : ((X - C (a t)) ^ (2 * n)) ^ e ∣ C l * partialFractionNumerator a c d s₁ ^ e * partialFractionDenominator a s₂ ^ e := by
    rw [h]
    exact hDBound.mul_left _
  rw [← pow_mul] at hL
  have hL' := hp.pow_dvd_of_dvd_mul_right _
    (fun h' ↦ linear_not_dvd_den_of_absent hno (hp.dvd_of_dvd_pow h')) hL
  have hKeyIneq : ¬ (X - C (a t)) ∣ C l := by
    rw [dvd_iff_isRoot, IsRoot, eval_C]
    exact hl
  have hN := hp.pow_dvd_of_dvd_mul_left _ hKeyIneq hL'
  rw [pow_mul] at hN
  exact full_pole_pow_not_dvd_num ht (hUpperEstimate t ht) ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd he.ne').1 hN)

end ArithmeticResults.DegreeTheory
