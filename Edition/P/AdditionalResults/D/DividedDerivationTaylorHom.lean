/- Reading edition
Proves the product rules for factorial-normalized iterated derivations and constructs the
corresponding multivariate Taylor series ring homomorphism.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction
import P.AdditionalResults.T.TaylorHomomorphismsFromDerivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.TaylorSeries2

open Finset CyclicIsogenyBounds.PeriodMethod.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def dividedDerivative (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem iterate_eq_linear_map_pow (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem divided_deriv_add (D : Derivation ℂ B B) (k : ℕ) (a b : B) : dividedDerivative D k (a + b) = dividedDerivative D k a + dividedDerivative D k b := by
  simp [dividedDerivative, map_add, smul_add]

theorem divided_deriv_sum {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    dividedDerivative D k (∑ i ∈ s, f i) = ∑ i ∈ s, dividedDerivative D k (f i) := by
  simp [dividedDerivative, map_sum, smul_sum]

theorem divided_deriv_smul (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : dividedDerivative D k (c • b) = c • dividedDerivative D k b := by
  simp [dividedDerivative, map_smul, smul_comm c]

theorem inv_factorial_mul_choose2 (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := CyclicIsogenyBounds.G.Iterate3.choose_mul_factorials (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem divided_deriv_mul (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    dividedDerivative D k (a * b) = ∑ hInjective28 ∈ antidiagonal k, dividedDerivative D hInjective28.1 a * dividedDerivative D hInjective28.2 b := by
  unfold dividedDerivative
  rw [← iterate_eq_linear_map_pow, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    CyclicIsogenyBounds.G.Iterate3.iterate_derivation_mul2, smul_sum]
  refine sum_congr rfl fun hInjective28 hij => ?_
  obtain ⟨i, j⟩ := hInjective28
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← iterate_eq_linear_map_pow, ← iterate_eq_linear_map_pow, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_factorial_mul_choose2]
  rfl

def dividedMultiDeriv {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • multiDeriv δ μ b

theorem multi_deriv_fin_zero (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : multiDeriv δ μ b = b := rfl

theorem multi_deriv_fin_succ {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    multiDeriv δ μ b = (⇑(δ 0))^[μ 0] (multiDeriv (fun j => δ j.succ) μ.tail b) := by
  unfold multiDeriv
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem divided_multi_deriv_fin_succ {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    dividedMultiDeriv δ μ b = dividedDerivative (δ 0) (μ 0) (dividedMultiDeriv (fun j => δ j.succ) μ.tail b) := by
  unfold dividedMultiDeriv dividedDerivative
  rw [multi_deriv_fin_succ, iterate_eq_linear_map_pow, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem divided_multi_deriv_add {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    dividedMultiDeriv δ μ (a + b) = dividedMultiDeriv δ μ a + dividedMultiDeriv δ μ b := by
  induction n with
  | zero => simp [dividedMultiDeriv, multi_deriv_fin_zero, smul_add]
  | succ n ih => rw [divided_multi_deriv_fin_succ, divided_multi_deriv_fin_succ, divided_multi_deriv_fin_succ, ih, divided_deriv_add]

theorem divided_multi_deriv_smul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    dividedMultiDeriv δ μ (c • b) = c • dividedMultiDeriv δ μ b := by
  induction n with
  | zero => simp [dividedMultiDeriv, multi_deriv_fin_zero]
  | succ n ih => rw [divided_multi_deriv_fin_succ, divided_multi_deriv_fin_succ, ih, divided_deriv_smul]

theorem divided_multi_deriv_sum {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : dividedMultiDeriv δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, dividedMultiDeriv δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := divided_multi_deriv_add δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, divided_multi_deriv_add, ih]

theorem divided_deriv_zero (D : Derivation ℂ B B) (k : ℕ) : dividedDerivative D k (0 : B) = 0 := by
  simp [dividedDerivative]

theorem divided_deriv_one (D : Derivation ℂ B B) (k : ℕ) : dividedDerivative D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [dividedDerivative]
  · simp only [dividedDerivative, ← iterate_eq_linear_map_pow, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [iterate_eq_linear_map_pow, map_zero, smul_zero]
    simp

theorem divided_multi_deriv_one {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    dividedMultiDeriv δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [dividedMultiDeriv, multi_deriv_fin_zero, this]
  | succ n ih =>
    rw [divided_multi_deriv_fin_succ, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, divided_deriv_one]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, divided_deriv_zero, if_neg this]

theorem finsupp_cons_add_cons {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem finsupp_tail_add {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem divided_multi_deriv_mul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    dividedMultiDeriv δ μ (a * b) = ∑ p ∈ antidiagonal μ, dividedMultiDeriv δ p.1 a * dividedMultiDeriv δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [dividedMultiDeriv, multi_deriv_fin_zero]
  | succ n ih =>
    rw [divided_multi_deriv_fin_succ, ih, divided_deriv_sum]
    simp only [divided_deriv_mul]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← finsupp_tail_add, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, finsupp_cons_add_cons, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [divided_multi_deriv_fin_succ, divided_multi_deriv_fin_succ]

theorem map_inv_nat_cast_smul (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem taylor_series_apply {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    formalTaylorSeries2 δ α b μ = α (dividedMultiDeriv δ μ b) := by
  unfold formalTaylorSeries2 dividedMultiDeriv
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := map_inv_nat_cast_smul α _ hP (multiDeriv δ μ b)
  push_cast at this
  rw [this]

theorem coeff_taylor_series3 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (formalTaylorSeries2 δ α b) = α (dividedMultiDeriv δ μ b) :=
  taylor_series_apply δ α b μ

def taylorSeriesRingHom {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := formalTaylorSeries2 δ α
  map_one' := by
    ext μ
    rw [coeff_taylor_series3, divided_multi_deriv_one, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [coeff_taylor_series3, divided_multi_deriv_mul, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, coeff_taylor_series3, coeff_taylor_series3]
  map_zero' := by
    ext μ
    have h := divided_multi_deriv_add δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [coeff_taylor_series3, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, coeff_taylor_series3, coeff_taylor_series3, coeff_taylor_series3, divided_multi_deriv_add, map_add]

end

end CyclicIsogenyBounds.PeriodMethod.TaylorSeries2

namespace CyclicIsogenyBounds.PeriodMethod.Z

theorem exists_taylor_series_ring_hom : MatrixSubspaceSizeProperties := by
  intro B _ _ n δ _ α
  exact ⟨TaylorSeries2.taylorSeriesRingHom δ α, fun _ => rfl⟩

end CyclicIsogenyBounds.PeriodMethod.Z
