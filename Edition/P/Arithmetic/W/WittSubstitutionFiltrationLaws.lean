/- Reading edition
Relates real indexed weights to integer weight filtrations, tracks filtration degrees of
Witt variables, constants and the pivot tail, and uses these to establish the substitution
laws for the scaled Witt substitution map.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem index_weight_mul_pow_eq_weight_mul {σ : Type} (c : σ → ℕ) (a : WittMultiIndex (fun _ : σ => n)) :
    indexWeight p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : CoordIndex (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    simp only [indexWeight, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, coordWeight, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem mem_weight_at_most_of_weight_filtration {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : CoordPolynomial K (fun _ : σ => n)}
    (h : Q ∈ (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weightAtMost p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
  rw [WittAuxiliary.weight_nat_cast] at h1
  have h2 : ((Finsupp.weight (fun v : CoordIndex (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), index_weight_mul_pow_eq_weight_mul]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem weight_add_const_mul {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem weight_zero_fun {σ : Type} (a : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem weight_indicator_eq {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def slotIndicatorNat : ExtendedIndex2 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem has_witt_degree_bound_int_cast4 (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WittAuxiliary.HasWittDegreeBound (p := p) (WittAuxiliary.weightFiltration2 K u) 0 m (c : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast, ← map_intCast (C : K →+* CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))]
  exact WittAuxiliary.C_mem_weightFiltration u _

theorem has_witt_degree_bound_witt_variables_inl (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) γ m (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittAuxiliary.weightFiltration_monotone u (h j hj) (WittAuxiliary.X_mem_weightFiltration u _)
  · exact zero_mem _

theorem pivotTail_degreeBound (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(pairGradingTwist, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) γ m (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [pivotTailWitt, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittAuxiliary.weightFiltration_monotone u (h j hj) (WittAuxiliary.X_mem_weightFiltration u _)
  · exact zero_mem _

theorem truncatedInversePow_degreeBound (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (levelStepCount m : ℕ)
    (hν : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) γ m (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) (((n : ℤ) - 1) * γ) m (truncatedInversePow (ι := ι) (φ := φ) (s := s) p K n levelStepCount) := by
  unfold truncatedInversePow
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((has_witt_degree_bound_int_cast4 u m _).mul (hν.pow i)).of_eq2 (zero_add _)).mono (WittAuxiliary.weightFiltration_monotone u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem scaled_variable_degreeBound (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ) (offset19 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι)
    (levelStepCount j : ℕ) (hx : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) offset19 j (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l)))
    (hν : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) γ j (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) :
    (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) * truncatedInversePow p K n levelStepCount).coeff j ∈
      (WittAuxiliary.weightFiltration2 K u).F ((offset19 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (truncatedInversePow_degreeBound u hγ levelStepCount j hν)) j le_rfl

theorem scaledSubstitution_eq_aeval (k : ℕ) (τ : ι → ℝ) :
    scaledSubstitution (s := s) (φ := φ) p K n k τ = aeval fun v : CoordIndex (fun _ : ι => n) =>
      (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl v.1.1) * truncatedInversePow p K n (ackermannBound2 n k τ v.1.1)).coeff v.1.2 := rfl

theorem scaledSubstitution_X (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    scaledSubstitution (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : CoordIndex (fun _ : ι => n))) =
      (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) * truncatedInversePow p K n (ackermannBound2 n k τ l)).coeff j :=
  aeval_X _ _

theorem scaledSubstitution_monomial_mem (k : ℕ) (τ : ι → ℝ) (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ)
    (G : CoordIndex (fun _ : ι => n) → ℤ)
    (hG : ∀ v : CoordIndex (fun _ : ι => n), (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl v.1.1) *
      truncatedInversePow p K n (ackermannBound2 n k τ v.1.1)).coeff v.1.2 ∈ (WittAuxiliary.weightFiltration2 K u).F (G v))
    (a : WittMultiIndex (fun _ : ι => n)) (c : K) :
    scaledSubstitution (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WittAuxiliary.weightFiltration2 K u).F (Finsupp.weight G a) := by
  rw [scaledSubstitution_eq_aeval]
  have hC : ∀ c : K, algebraMap K (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) c ∈ (WittAuxiliary.weightFiltration2 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WittAuxiliary.C_mem_weightFiltration u c
  exact WittAuxiliary.Filtration2.aeval_mem_of_weight_le (WittAuxiliary.weightFiltration2 K u) (WittAuxiliary.weightFiltration_monotone u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem scaledSubstitution_mem_nonpos (k : ℕ) (τ : ι → ℝ) (u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(pairGradingTwist, j), hj.2⟩ ≤ 0) (P : CoordPolynomial K (fun _ : ι => n)) :
    scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ (WittAuxiliary.weightFiltration2 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : CoordIndex (fun _ : ι => n), (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl v.1.1) *
      truncatedInversePow p K n (ackermannBound2 n k τ v.1.1)).coeff v.1.2 ∈ (WittAuxiliary.weightFiltration2 K u).F ((fun _ => 0) v) := fun v =>
    WittAuxiliary.weightFiltration_monotone u (le_of_eq (by simp))
      (scaled_variable_degreeBound u 0 le_rfl v.1.1 _ v.1.2
        (has_witt_degree_bound_witt_variables_inl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (pivotTail_degreeBound u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := scaledSubstitution_monomial_mem k τ u _ hG a (P.coeff a)
  rwa [weight_zero_fun] at h

theorem scaledSubstitution_monomial_weight_le (k : ℕ) (τ : ι → ℝ) (card_fin_fun_le_pow_self : ExtendedIndex2 ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, card_fin_fun_le_pow_self (Sum.inl l) ≤ c l) (hg : card_fin_fun_le_pow_self pairGradingTwist ≤ g) (a : WittMultiIndex (fun _ : ι => n)) (c₀ : K) :
    scaledSubstitution (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weightAtMost p _ K (fun l => (card_fin_fun_le_pow_self l : ℝ))
      (indexWeight p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * indexWeight p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) → ℤ := fun v => ((card_fin_fun_le_pow_self v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : CoordIndex (fun _ : ι => n), (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl v.1.1) *
      truncatedInversePow p K n (ackermannBound2 n k τ v.1.1)).coeff v.1.2 ∈ (WittAuxiliary.weightFiltration2 K u).F
        ((fun v : CoordIndex (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WittAuxiliary.weightFiltration_monotone u (le_of_eq (by push_cast; ring))
      (scaled_variable_degreeBound u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (has_witt_degree_bound_witt_variables_inl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (pivotTail_degreeBound u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_weight_at_most_of_weight_filtration card_fin_fun_le_pow_self (scaledSubstitution_monomial_mem k τ u _ hG a c₀)
  rw [weight_add_const_mul, WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast] at h
  refine mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans (le_of_eq ?_)
  have hCAux := index_weight_mul_pow_eq_weight_mul (p := p) c a
  have hConstGAux := index_weight_mul_pow_eq_weight_mul (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -hCAux - ((n : ℝ) - 1) * hConstGAux

theorem truncatedInversePow_coeff_zero (hn : 0 < n) (levelStepCount : ℕ) : (truncatedInversePow (ι := ι) (φ := φ) (s := s) p K n levelStepCount).coeff 0 = 1 := by
  let c₀ : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) →+* CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (pivotTailWitt p K n) = 0 := by simp [c₀, pivotTailWitt]
  have e : (truncatedInversePow (ι := ι) (φ := φ) (s := s) p K n levelStepCount).coeff 0 = c₀ (truncatedInversePow p K n levelStepCount) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, truncatedInversePow, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem wittVariables_coeff_zero_eq_X {σ : Type} (hn : 0 < n) (l : σ) :
    (wittVariables p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : CoordIndex (fun _ : σ => n)) := by
  simp only [wittVariables, WittVector.coeff_mk]
  exact dif_pos hn

theorem scaledSubstitution_comp_frobeniusLift (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (scaledSubstitution (s := s) (φ := φ) p K n k τ).comp (wittFrobeniusSubstitution p (fun _ : ι => n) K) =
      (wittFrobeniusSubstitution p (fun _ : ExtendedIndex2 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : scaledSubstitution (s := s) (φ := φ) p K n k τ ((wittVariables p (fun _ : ι => n) K l).coeff 0) =
      (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (wittVariables_coeff_zero_eq_X hn l)).trans (scaledSubstitution_X k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, truncatedInversePow_coeff_zero hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem substitution_laws : SubstitutionLaws2 := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := scaledSubstitution_mem_nonpos (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = special_sets_and_minimal_closure n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
    rw [weight_indicator_eq] at h1
    show b (special_sets_and_minimal_closure n hn) = 0
    omega
  ·
    have h := scaledSubstitution_mem_nonpos (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((slotIndicatorNat (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ)) (fun l j hj => by simp [slotIndicatorNat])
      (fun j hj => by simp [slotIndicatorNat, pairGradingTwist]) P
    have h' := mem_weight_at_most_of_weight_filtration slotIndicatorNat h
    have hω : ∀ l, slotIndicatorWeight (ι := ι) (φ := φ) (s := s) l ≤ (slotIndicatorNat l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [slotIndicatorWeight, slotIndicatorNat]
    refine mem_weightAtMost_iff.2 fun b hb => (indexWeight_mono hω b).trans ((mem_weightAtMost_iff.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, extendedWeight (ι := ι) (φ := φ) (s := s) n k τ l ≤ (extendedWeightNat n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [extendedWeight, extendedWeightNat]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : scaledSubstitution (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weightAtMost p _ K (fun l => (extendedWeightNat n k τ l : ℝ))
        (indexWeight p (fun l => (ackermannBound2 n k τ l : ℝ)) a + ((n : ℝ) - 1) * indexWeight p 1 a) := by
      have := scaledSubstitution_monomial_weight_le (s := s) (φ := φ) (p := p) (K := K) k τ (extendedWeightNat n k τ) (ackermannBound2 n k τ) 1
        (fun l => le_rfl) (by simp [extendedWeightNat, pairGradingTwist]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine mem_weightAtMost_iff.2 fun b hb => (indexWeight_mono hω b).trans ((mem_weightAtMost_iff.1 h b hb).trans ?_)
    exact add_le_add (mem_weightAtMost_iff.1 he a ha) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : scaledSubstitution (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weightAtMost p _ K 1
        (indexWeight p 1 a + ((n : ℝ) - 1) * indexWeight p 1 a) := by
      have := scaledSubstitution_monomial_weight_le (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1) (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans ?_
    calc indexWeight p 1 a + ((n : ℝ) - 1) * indexWeight p 1 a = n * indexWeight p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (scaledSubstitution_comp_frobeniusLift hn k τ) _

end ArithmeticCore.E.PositivelyHomogeneous
