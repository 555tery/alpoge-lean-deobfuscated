/- Reading edition
Defines an integer indexed filtration and combines weighted coefficient estimates for Witt
arithmetic with index inequalities to establish the perturbed evaluation reduction.
-/

import P.Arithmetic.P.PerturbedWittEvaluationReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace PerturbedEvaluationReduction

private def scaledFiltration2 (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  evalSpace p K (m + 1) w ((n : ℝ) / p ^ m)

private def wittCoordWeight5 (p m D : ℕ) {κ : Type} (v : CoordIndex fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem scaled_filtration_laws (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (scaledFiltration2 p m K w) ∧ (1 : S) ∈ scaledFiltration2 p m K w 0 ∧
      ∀ a b, scaledFiltration2 p m K w a * scaledFiltration2 p m K w b ≤ scaledFiltration2 p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLLe p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [scaledFiltration2] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [scaledFiltration2, Int.cast_add] at this ⊢
    rwa [add_div]

private def WittCoeffFiltrationBound (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    scaledFiltration2 p m K w (Finsupp.weight (wittCoordWeight5 p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem WittCoeffFiltrationBound.mono (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)} (ha : WittCoeffFiltrationBound p m D K w γ a) :
    WittCoeffFiltrationBound p m D K w γ' a := by
  intro j hj I
  refine (scaled_filtration_laws hSLLe w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_coeff_bound_zero (γ : ℤ) :
    WittCoeffFiltrationBound p m D K w γ (0 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem witt_coeff_bound_one (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) :
    WittCoeffFiltrationBound p m D K w 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [scaledFiltration2] using (hSLLe p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem witt_coeff_bound_map_const (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) {e : ℕ} {s : WittVector p S}
    (hs : WittWeightBound p K (m + 1) w (e : ℝ) s) :
    WittCoeffFiltrationBound p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((hSLLe p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hPowPos7.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem witt_coeff_bound_variables (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (a : κ) :
    WittCoeffFiltrationBound p m D K w (D : ℤ) (wittVariables p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [wittVariables, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : CoordIndex fun _ : κ => m + 1,
        Finsupp.weight (wittCoordWeight5 p m D) (Finsupp.single v 1) = wittCoordWeight5 p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [wittCoordWeight5, sub_self]
    simpa [scaledFiltration2] using (hSLLe p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section GaussianRayAgreement
variable (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include hSLLe hSub

private theorem weighted_coeff_bound_add_and_mul :
    (∀ γ (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), WittCoeffFiltrationBound p m D K w γ a →
      WittCoeffFiltrationBound p m D K w γ b → WittCoeffFiltrationBound p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), WittCoeffFiltrationBound p m D K w γ a →
      WittCoeffFiltrationBound p m D K w γ' b → WittCoeffFiltrationBound p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := scaled_filtration_laws (p := p) (m := m) (K := K) hSLLe w
  obtain ⟨hAdd2, hProdBound, -⟩ := hSub p m K S κ (scaledFiltration2 p m K w) (wittCoordWeight5 p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (hAdd2 γ a b ha hb).1, hProdBound⟩

private theorem witt_coeff_bound_sum {α : Type} (γ : ℤ) (f : α → WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, WittCoeffFiltrationBound p m D K w γ (f i)) :
    WittCoeffFiltrationBound p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_coeff_bound_zero (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (weighted_coeff_bound_add_and_mul hSLLe hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem weighted_coeff_bound_variable_pow (a : κ) (n : ℕ) :
    WittCoeffFiltrationBound p m D K w ((D : ℤ) * n) (wittVariables p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using witt_coeff_bound_one (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) hSLLe
  | succ n ih =>
    rw [pow_succ]
    refine WittCoeffFiltrationBound.mono hSLLe (le_of_eq ?_)
      ((weighted_coeff_bound_add_and_mul hSLLe hSub).2 _ _ _ _ ih (witt_coeff_bound_variables (D := D) (K := K) (w := w) hSLLe a))
    push_cast
    ring

private theorem weighted_coeff_bound_prod_powers (e : κ →₀ ℕ) (s : Finset κ) :
    WittCoeffFiltrationBound p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, wittVariables p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_coeff_bound_one (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) hSLLe
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine WittCoeffFiltrationBound.mono hSLLe (le_of_eq ?_)
      ((weighted_coeff_bound_add_and_mul hSLLe hSub).2 _ _ _ _ (weighted_coeff_bound_variable_pow hSLLe hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem weighted_coeff_bound_poly_eval [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, WittWeightBound p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    WittCoeffFiltrationBound p m D K w 0 (eval₂Hom (WittVector.map C) (wittVariables p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine witt_coeff_bound_sum hSLLe hSub _ _ _ fun a _ => ?_
  refine WittCoeffFiltrationBound.mono hSLLe (le_of_eq ?_)
    ((weighted_coeff_bound_add_and_mul hSLLe hSub).2 _ _ _ _ (witt_coeff_bound_map_const hSLLe (hf a))
      (weighted_coeff_bound_prod_powers hSLLe hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end GaussianRayAgreement

private theorem witt_coeff_bound_of_weighted_span_bounds (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : CoordinateFamily p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, WittWeightBound p K (m + 1) w c (x l))
    (hg : ∀ l a, WittWeightBound p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    WittCoeffFiltrationBound p m D K w (-(c : ℤ)) (perturbedWittFamily p m x g l) := by
  have h := (weighted_coeff_bound_add_and_mul hSLLe hSub).1 _ _ _ (witt_coeff_bound_map_const (D := D) hSLLe (hx l))
    (WittCoeffFiltrationBound.mono hSLLe (by omega) (weighted_coeff_bound_poly_eval hSLLe hSub (g l) (hg l)))
  exact h

private theorem chart_weight_le_mul_prime_weight {p m D : ℕ} {κ : Type} (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (wittCoordWeight5 p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : CoordIndex fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, wittCoordWeight5]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem neg_mul_weight_le_shifted_weight {p m : ℕ} {ι : Type} (c : ℕ) (I : WittMultiIndex fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem weight_le_mul_pow_of_index_weight_le {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : WittMultiIndex fun _ : ι => m + 1) (h : indexWeight p 1 I ≤ k) :
    Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      indexWeight p 1 I * p ^ m := by
    simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h hPowPos7.le
  exact_mod_cast this

private theorem twice_prime_weight_le_index {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : CoordIndex fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem bound_aux_le {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end PerturbedEvaluationReduction

open PerturbedEvaluationReduction in
theorem perturbed_evaluation_reduction : PerturbedEvaluationReduction := by
  intro hSLLe hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := scaled_filtration_laws (p := p) (m := m) (K := K) hSLLe w
  obtain ⟨-, -, hMon⟩ := hSub p m K S (σ ⊕ ν) (scaledFiltration2 p m K w)
    (wittCoordWeight5 p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have hPoint4 := fun l => witt_coeff_bound_of_weighted_span_bounds hSLLe hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := hMon (σ ⊕ ν) (fun _ => -(c : ℤ)) _ hPoint4
  have hVanish3 : Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (twice_prime_weight_le_index (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have hWeightEq5 : Finsupp.weight (wittCoordWeight5 p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (chart_weight_le_mul_prime_weight I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hVanish3) (by positivity))
  have hkm2 : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (bound_aux_le hkm2)
  have hfin : scaledFiltration2 p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      evalSpace p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [scaledFiltration2]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have hIndexAux2 := weight_le_mul_pow_of_index_weight_le (p := p) (m := m) (k := k) I' (hB hI')
  have hn := neg_mul_weight_le_shifted_weight (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left hIndexAux2 hA
  push_cast at hbound hWeightEq5 hB' hn ⊢
  nlinarith

end ArithmeticCore.FixedDegree2
