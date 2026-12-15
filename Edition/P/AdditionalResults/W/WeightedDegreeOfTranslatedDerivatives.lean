/- Reading edition
Tracks weighted monomial support through elliptic translation, differentiation and
specialization to prove that the resulting polynomials use only selected coordinates and
have total degree at most 12D.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def GroundRelation (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem groundRelation_mono {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ GroundRelation A g N) :
    p ∈ GroundRelation A g N' := by
  rw [GroundRelation, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem mul_mem_groundRelation {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ GroundRelation A g N) (hq : q ∈ GroundRelation A g N') :
    p * q ∈ GroundRelation A g (N + N') := by
  classical
  rw [GroundRelation, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem constant_mem_weighted_support (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ GroundRelation A g 0 := by
  classical
  rw [GroundRelation, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem variable_mem_weighted_support2 {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ GroundRelation A g (g x) := by
  classical
  rw [GroundRelation, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem pow_mem_groundRelation {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ GroundRelation A g N) (n : ℕ) :
    p ^ n ∈ GroundRelation A g (n * N) := by
  induction n with
  | zero => simpa using constant_mem_weighted_support (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_groundRelation ih hp

theorem prod_mem_weighted_support {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ GroundRelation A g (a i)) : (∏ i ∈ t, f i) ∈ GroundRelation A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using constant_mem_weighted_support (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_groundRelation (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map_mem_of_monomial_mem {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ GroundRelation B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ GroundRelation A g N) :
    φ p ∈ GroundRelation B g' N' := by
  rw [GroundRelation, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem pderiv_mem_weighted_support {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ GroundRelation A g N) :
    pderiv x p ∈ GroundRelation A g N := by
  classical
  refine map_mem_of_monomial_mem (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, GroundRelation, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem aeval_mem_of_weight_zero {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ GroundRelation A g 0) :
    Polynomial.aeval q P ∈ GroundRelation A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact groundRelation_mono (Nat.zero_le _) (by simpa using pow_mem_groundRelation hq i)

theorem mem_weighted_support_iff {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ GroundRelation A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [GroundRelation, mem_restrictSupport_iff]
  rfl

end Graded

def allowedPairVariables (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ terms J}

def leftVariableWeight : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem left_index_mem_selected_coords {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ terms J :=
  ⟨i, hi, Or.inl rfl⟩

theorem right_index_mem_selected_coords {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ terms J :=
  ⟨i, hi, Or.inr rfl⟩

theorem left_x_mem_weight_one {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : hFixX i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 1 :=
  variable_mem_weighted_support2 (g := leftVariableWeight) (fun k hk => by cases hk; exact left_index_mem_selected_coords hi)

theorem left_y_mem_weight_one {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : fixCoord i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 1 :=
  variable_mem_weighted_support2 (g := leftVariableWeight) (fun k hk => by cases hk; exact right_index_mem_selected_coords hi)

theorem right_x_mem_weight_bound {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : secondVariable i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N :=
  groundRelation_mono (Nat.zero_le _) (variable_mem_weighted_support2 (g := leftVariableWeight) (fun k hk => by cases hk))

theorem right_y_mem_weight_bound {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : fourthVariable i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N :=
  groundRelation_mono (Nat.zero_le _) (variable_mem_weighted_support2 (g := leftVariableWeight) (fun k hk => by cases hk))

theorem add_x_numerator_mem_weight_three (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    additionXNumerator l i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 3 := by
  have h1 : fixCoord i - fourthVariable i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 1 := Submodule.sub_mem _ (left_y_mem_weight_one hi) (right_y_mem_weight_bound i)
  have h2 : hFixX i - secondVariable i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 1 := Submodule.sub_mem _ (left_x_mem_weight_one hi) (right_x_mem_weight_bound i)
  have h3 : MvPolynomial.C (legendreA2Coeff l) + hFixX i + secondVariable i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (groundRelation_mono (Nat.zero_le _) (constant_mem_weighted_support _)) (left_x_mem_weight_one hi))
      (right_x_mem_weight_bound i)
  have := mul_mem_groundRelation h3 (pow_mem_groundRelation h2 2)
  exact Submodule.sub_mem _ (groundRelation_mono (by norm_num) (pow_mem_groundRelation h1 2)) this

theorem cleared_translate_mem_weight_bound (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : transformedPolynomial2 l J D F ∈ GroundRelation (allowedPairVariables J) leftVariableWeight (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (hFixX i - secondVariable i) ^ (2 * D - 2 * m i) * additionXNumerator l i ^ m i else secondVariable i ^ m i) ∈
        GroundRelation (allowedPairVariables J) leftVariableWeight (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : hFixX i - secondVariable i ∈ GroundRelation (allowedPairVariables J) leftVariableWeight 1 := Submodule.sub_mem _ (left_x_mem_weight_one hi) (right_x_mem_weight_bound i)
      refine groundRelation_mono ?_ (mul_mem_groundRelation (pow_mem_groundRelation h2 _) (pow_mem_groundRelation (add_x_numerator_mem_weight_three l hi) _))
      omega
    · exact groundRelation_mono (Nat.zero_le _) (by simpa using pow_mem_groundRelation (right_x_mem_weight_bound (J := J) (N := 0) i) (m i))
  have := prod_mem_weighted_support Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using mul_mem_groundRelation (constant_mem_weighted_support (A := allowedPairVariables J) (g := leftVariableWeight) (F.coeff m)) this

theorem right_curve_deriv_mem_weight_bound {l : ℂ} (Λ : PeriodData l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : PairedCoordinatePolynomial}
    (hq : q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N) : rightCurveDerivation Λ i q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N := by
  simp only [rightCurveDerivation, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := mul_mem_groundRelation (right_y_mem_weight_bound (J := J) (N := 0) i) (pderiv_mem_weighted_support (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := mul_mem_groundRelation (aeval_mem_of_weight_zero (N := 0) (Polynomial.derivative (Λ.toPoint2 i)) (right_x_mem_weight_bound (J := J) (N := 0) i))
      (pderiv_mem_weighted_support (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem right_directional_mem_weight_bound {l : ℂ} (Λ : PeriodData l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : PairedCoordinatePolynomial}
    (hq : q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N) : rightDirectionalDerivation Λ v q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • rightCurveDerivation Λ i) q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (right_curve_deriv_mem_weight_bound Λ j hq)) ih
  exact key Finset.univ

theorem mixed_deriv_mem_weight_bound {l : ℂ} (Λ : PeriodData l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : PairedCoordinatePolynomial}
    (hq : q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N) : rightMixedDerivative Λ κ q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : PairedCoordinatePolynomial), r ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N →
      (⇑(rightDirectionalDerivation Λ v))^[k] r ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact right_directional_mem_weight_bound Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem spec_inl_X (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem spec_inr_X (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem spec_mem_weighted_support {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : PairedCoordinatePolynomial}
    (hq : q ∈ GroundRelation (allowedPairVariables J) leftVariableWeight N) : spec a q ∈ GroundRelation (terms J) (fun _ => 1) N := by
  classical
  refine map_mem_of_monomial_mem (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ GroundRelation (terms J) (fun _ => 1) (s x * leftVariableWeight x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [spec_inl_X]
      by_cases hk : k ∈ terms J
      · have := pow_mem_groundRelation (variable_mem_weighted_support2 (A := terms J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [leftVariableWeight, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using constant_mem_weighted_support (A := terms J) (g := fun _ => 1) (1 : ℂ)
    · rw [spec_inr_X]
      have := pow_mem_groundRelation (constant_mem_weighted_support (A := terms J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [leftVariableWeight, Sum.elim_inr, mul_zero] using this
  have := prod_mem_weighted_support s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * leftVariableWeight x = Finsupp.weight leftVariableWeight s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := mul_mem_groundRelation (constant_mem_weighted_support (A := terms J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact groundRelation_mono hw h2

theorem supported_and_degree_of_unit_weight {J : Finset (Fin 4)} {N : ℕ} {b : ArithmeticCompatibleForms} (hb : b ∈ GroundRelation (terms J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (terms J) ∧ b.totalDegree ≤ N := by
  rw [mem_weighted_support_iff] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, hDCond⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hDCond) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

theorem translated_deriv_support_and_degree : Z.TranslationSupportAndDegreeBound := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact supported_and_degree_of_unit_weight (spec_mem_weighted_support _ (mixed_deriv_mem_weight_bound Λ κ (cleared_translate_mem_weight_bound l J D F hF)))

end CyclicIsogenyBounds.PeriodMethod
