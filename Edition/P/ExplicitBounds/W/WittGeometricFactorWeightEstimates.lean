/- Reading edition
Derives coordinate weight bounds for the Teichmüller geometric factor and its negative,
then controls evaluated denominators and relations using polynomial degree bounds.
-/

import P.ExplicitBounds.W.WittWeightsAndTruncatedTaylorOperators
import P.ExplicitBounds.C.CoefficientwiseWittWeightFiltrations

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section ApproximationBounds

omit [CharP K p] in
private theorem scaled_prime_power_weight_eq (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem geometric_factor_degree_bound {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (Construction6.TruncWittPoly K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration3 p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (teichmullerGeometricFactor n D) := by
  refine geometric_factor_witt_degree_bound n fun i hi => ?_
  rw [mem_weight_filtration_iff, scaled_prime_power_weight_eq hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem weight_le_of_geometric_filtration {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : Construction6.TruncWittPoly K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (scaledWeightFiltration3 p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ weightAtMost p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [mem_weight_filtration_iff, scaled_prime_power_weight_eq (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem geometric_factor_coeff_weight_le {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (Construction6.TruncWittPoly K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (teichmullerGeometricFactor n D).coeff j ∈
      weightAtMost p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  weight_le_of_geometric_filtration hj
    (geometric_factor_degree_bound (by omega) hD j (by omega))

omit [CharP K p] in
theorem neg_geometric_factor_coeff_weight_le {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (Construction6.TruncWittPoly K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-teichmullerGeometricFactor n D).coeff j ∈
      weightAtMost p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  weight_le_of_geometric_filtration hj
    ((geometric_factor_degree_bound (by omega) hD).neg2 j (by omega))

end ApproximationBounds

section Relations

omit [CharP K p] in
private theorem witt_variables_scaled_degree_one {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration3 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (wittVariables p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : CoordIndex fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (wittVariables p (fun _ : ι => n) K l).coeff j = X v := AdditionPullback.witt_variable_coeff_of_lt v
  rw [mem_weight_filtration_iff, hX]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [indexWeight, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem scalar_mem_scaled_filtration_zero {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (Construction6.TruncWittPoly K n ι) r ∈ (scaledWeightFiltration3 p K n τ u).F 0 := by
  rw [mem_weight_filtration_iff, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact const_mem_weight_at_most r le_rfl

omit [CharP K p] in
private theorem eval_witt_degree_le_total_degree {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittAuxiliary.Filtration2 S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, WittAuxiliary.HasWittDegreeBound Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittAuxiliary.HasWittDegreeBound Φ e m (Construction6.wittEval p K x P) := by
  rw [Construction6.wittEval, coe_eval₂Hom, eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  refine ((WittAuxiliary.HasWittDegreeBound.constantLift hK (P.coeff a)).mul (has_witt_degree_bound_prod_pow _ x a fun i _ =>
      hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem weight_le_of_scaled_filtration {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : Construction6.TruncWittPoly K n ι}
    (h : A ∈ (scaledWeightFiltration3 p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ weightAtMost p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [mem_weight_filtration_iff] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem denominator_coeff_weight_le (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (denominatorWittVector p K n (β := β) den).coeff j ∈
      weightAtMost p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  weight_le_of_scaled_filtration (Int.cast_natCast c)
    (eval_witt_degree_le_total_degree (weight_filtration_mono τ (by positivity)) (scalar_mem_scaled_filtration_zero τ _)
      (fun a => witt_variables_scaled_degree_one (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem relation_coeff_weight_le (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (Construction6.clearedFractionVector p K n den num l).coeff j ∈
      weightAtMost p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (scaledWeightFiltration3 p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    weight_filtration_mono τ (by positivity)
  have huni : ∀ l, WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration3 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (wittVariables p (fun _ : α ⊕ β => n) K l) := fun l =>
    witt_variables_scaled_degree_one (fun l => (hτ l).2) l hj
  have hK := scalar_mem_scaled_filtration_zero (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have hDenBound := eval_witt_degree_le_total_degree hΦ hK (fun a => huni (.inl a)) hden
  have hNumBound := eval_witt_degree_le_total_degree hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration3 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (Construction6.clearedFractionVector p K n den num l) := by
    simp only [Construction6.clearedFractionVector, sub_eq_add_neg]
    exact (hDenBound.mul (huni (.inr l))).add (hNumBound.neg2.mono hΦ (by omega))
  exact weight_le_of_scaled_filtration (by norm_num) (hrel j le_rfl)

end Relations

end ArithBounds.WittRegularity
