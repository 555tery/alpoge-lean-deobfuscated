/- Reading edition
Bounds coefficient sizes and total degrees of the extended integer polynomial system built
from given polynomials, and derives logarithmic estimates relating the coefficient size,
the parameter k and a prime q.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module

namespace FinalAssembly2

def CoeffBound {σ : Type} (P : MvPolynomial σ ℤ) (b : ℕ) : Prop := ∀ m, |P.coeff m| ≤ b

variable {σ τ : Type}

theorem coeff_bound_X (s : σ) : CoeffBound (X s : MvPolynomial σ ℤ) 1 := fun m => by
  classical
  rw [coeff_X']; split_ifs <;> simp

theorem CoeffBound.mono {P : MvPolynomial σ ℤ} {b c : ℕ} (h : CoeffBound P b) (hbc : b ≤ c) : CoeffBound P c :=
  fun m => (h m).trans (by exact_mod_cast hbc)

theorem CoeffBound.add {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : CoeffBound P b) (hQ : CoeffBound Q c) :
    CoeffBound (P + Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))

theorem CoeffBound.sub2 {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : CoeffBound P b) (hQ : CoeffBound Q c) :
    CoeffBound (P - Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (hP m) (hQ m))

theorem CoeffBound.X_mul {P : MvPolynomial σ ℤ} {b : ℕ} (s : σ) (hP : CoeffBound P b) : CoeffBound (X s * P) b := fun m => by
  classical
  rw [coeff_X_mul']; split_ifs
  · exact hP _
  · simp

theorem CoeffBound.sum2 {α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) (b : ℕ) (h : ∀ i, CoeffBound (P i) b) :
    CoeffBound (∑ i ∈ s, P i) (s.card * b) := fun m => by
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (P i).coeff m| ≤ ∑ i ∈ s, |(P i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (b : ℤ) := Finset.sum_le_sum fun i _ => h i m
    _ = ((s.card * b : ℕ) : ℤ) := by simp

theorem CoeffBound.rename {P : MvPolynomial σ ℤ} {b : ℕ} {f : σ → τ} (hf : Function.Injective f) (hP : CoeffBound P b) :
    CoeffBound (rename f P) b := fun m => by
  by_cases h : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push_neg at h
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hc; exact h u (mem_support_iff.mpr hc) hu]
    simp

theorem coeff_bound_extended_system {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, CoeffBound (ρ i) (2 ^ k))
    (hΛ : ∀ f, CoeffBound (Λ f) (2 ^ k)) (hμ : ∀ f, ∀ ψ ∈ use f, CoeffBound (μ f ψ) (2 ^ k))
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) :
    CoeffBound (extendedSystem2 ρ Λ μ use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact ((hρ i).rename Sum.inl_injective).mono (Nat.le_mul_of_pos_left _ (by omega))
  · simp only [extendedSystem2]
    have hs : ∀ b : Bool, CoeffBound (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ) (Finset.univ.card * 2 ^ k) := fun b =>
      CoeffBound.sum2 _ _ _ fun f => ((hΛ f).rename Sum.inl_injective).X_mul _
    refine ((((hs false).X_mul _).sub2 ((coeff_bound_X _).X_mul _)).sub2 (hs true)).mono ?_
    rw [Finset.card_univ]; nlinarith
  · cases b
    · simp only [extendedSystem2]
      split_ifs with hψ
      · rw [add_mul, one_mul, mul_assoc]
        refine (((coeff_bound_X _).add (((coeff_bound_X _).X_mul _).X_mul _)).sub2
          (((hμ f ψ hψ).rename Sum.inl_injective).X_mul _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
    · simp only [extendedSystem2]
      split_ifs with hψ
      · refine ((((hμ f ψ hψ).rename Sum.inl_injective).X_mul _).sub2 ((coeff_bound_X _).X_mul _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity

theorem totalDegree_X_mul_le {P : MvPolynomial σ ℤ} {d : ℕ} (s : σ) (h : P.totalDegree ≤ d) :
    (X s * P).totalDegree ≤ d + 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)

theorem totalDegree_extended_system_le {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : (extendedSystem2 ρ Λ μ use j).totalDegree ≤ k + 3 := by
  have hRename : ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ k →
      (rename (Sum.inl : ι → Ext ι Φ Ψ) P).totalDegree ≤ k := fun P hP => (totalDegree_rename_le _ _).trans hP
  have hSqLe : ∀ s t : Ext ι Φ Ψ, (X s * X t : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    totalDegree_X_mul_le s (by rw [totalDegree_X])
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact (hRename _ (hρ i)).trans (by omega)
  · simp only [extendedSystem2]
    have hs : ∀ b : Bool, (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ k + 1 := fun b =>
      (totalDegree_finset_sum _ _).trans (Finset.sup_le fun f _ => totalDegree_X_mul_le _ (hRename _ (hΛ f)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_X_mul_le _ (hs false)).trans (by omega)
    · exact (hSqLe _ _).trans (by omega)
    · exact (hs true).trans (by omega)
  · cases b
    · simp only [extendedSystem2]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [add_mul, one_mul, mul_assoc]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]; omega
          · exact (totalDegree_X_mul_le _ (hSqLe _ _)).trans (by omega)
        · exact (totalDegree_X_mul_le _ (hRename _ (hμ f ψ hψ))).trans (by omega)
      · simp
    · simp only [extendedSystem2]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_X_mul_le _ (hRename _ (hμ f ψ hψ))).trans (by omega)
        · exact (hSqLe _ _).trans (by omega)
      · simp

theorem integer_log_height_le_log {c : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : |c| ≤ b) : ArithmeticCore.integerLogHeight c ≤ Real.log b := by
  unfold ArithmeticCore.integerLogHeight
  apply Real.log_le_log (by positivity)
  refine max_le (by exact_mod_cast hb) ?_
  rw [← Int.cast_abs]; exact_mod_cast h

theorem log_coeff_size_le_four_mul (k : ℕ) (hk : 3 ≤ k) : Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) ≤ 4 * k := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity)
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem log_prime_bounds (k Q : ℕ) (θ : ℝ) (hk : 3 ≤ k) (hθ : (((100 * degreeScale2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (hQBound4 : (q : ℝ) ≤ 2 * ((degreeScale2 k : ℝ) * θ) ^ 10) :
    Real.log q ≤ θ ∧ (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ degreeScale2 k * θ := by
  set K : ℝ := ((degreeScale2 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, degreeScale2]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPos : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hInt2 : s ^ 2 ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have hTheta : 0 ≤ θ := le_trans (sq_nonneg _) hInt2
  have hR5 : r ^ 2 = θ := Real.sq_sqrt hTheta
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le hInt2
  have hr0 : 0 < r := by linarith
  have hThetaMulBound : K * θ ≤ r ^ 3 := by rw [← hR5]; nlinarith
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlog : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log hqPos2 hQBound4
    have hKThetaPos : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left hInt2 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log hKThetaPos hThetaMulBound
    rw [Real.log_pow] at e2
    have e3 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  constructor
  · nlinarith
  · have hThreeLtFour : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hKCube : (20 : ℝ) * k ^ 3 * 31 ≤ 100 * K * K := by
      nlinarith
    have : (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hQ
    have hQReal : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
    have hNonneg26 : (0 : ℝ) ≤ Q * r := by positivity
    calc (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := this
      _ = (20 * k ^ 3 * 31) * (Q * r) := by ring
      _ ≤ (100 * K * K) * (Q * r) := mul_le_mul_of_nonneg_right hKCube hNonneg26
      _ = K * r * ((Q : ℝ) * (100 * K)) := by ring
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left hQReal (by positivity)
      _ = K * θ := by rw [← hR5]; ring

end FinalAssembly2
end ArithmeticCore.Flat
