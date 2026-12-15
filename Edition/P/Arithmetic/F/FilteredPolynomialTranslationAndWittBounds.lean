/- Reading edition
Develops coefficient bounds under polynomial translation, identifies constant and linear
coefficients by evaluation and differentiation, and applies these estimates to filtered
Witt vectors.
-/

import P.Arithmetic.F.FilteredWittCoordinateInverseStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace FilteredWittTranslationReduction

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def coeffsInFiltration (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem coeffs_in_filtration_mono (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q) : coeffsInFiltration Φ e' q :=
  fun a => hmono h (hq a)

private theorem coeffs_in_filtration_const {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    coeffsInFiltration Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem coeffs_in_filtration_var (hmono : Monotone Φ) (hBase4 : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : coeffsInFiltration Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) hBase4
  · exact zero_mem _

private theorem coeffs_in_filtration_add {e : ℕ} {q r : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q)
    (hr : coeffsInFiltration Φ e r) : coeffsInFiltration Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem coeffs_in_filtration_sub {e : ℕ} {q r : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q)
    (hr : coeffsInFiltration Φ e r) : coeffsInFiltration Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem coeffs_in_filtration_sum {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, coeffsInFiltration Φ e (f b)) : coeffsInFiltration Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem coeffs_in_filtration_mul (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q) (hr : coeffsInFiltration Φ e' r) :
    coeffsInFiltration Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem coeffs_in_filtration_one (hBase4 : (1 : A) ∈ Φ 0) : coeffsInFiltration Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact coeffs_in_filtration_const hBase4

private theorem coeffs_in_filtration_pow (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q) (n : ℕ) : coeffsInFiltration Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using coeffs_in_filtration_one hBase4
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffs_in_filtration_mul hmul ih hq

private theorem coeffs_in_filtration_prod (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, coeffsInFiltration Φ (d b) (f b)) :
    coeffsInFiltration Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffs_in_filtration_one hBase4
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffs_in_filtration_mul hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem prod_mem_filtration_sum2 (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hBase4
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem det_mem_filtration (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := prod_mem_filtration_sum2 hBase4 hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem adjugate_entry_mem_filtration (hmono : Monotone Φ) (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine det_mem_filtration hBase4 hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) hBase4
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeff_mul_const_add_var (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem translated_coeff_zero_eq_eval (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeff_mul_const_add_var, hf, coeff_mul_X']
    simp [mul_comm]

private theorem translated_linear_coeff_eq_pderiv (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hNonzero : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, hNonzero]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeff_mul_const_add_var _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [translated_coeff_zero_eq_eval, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem translated_coeffs_in_filtration {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (hIndexWeightEq : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    coeffsInFiltration Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, coeffsInFiltration Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => coeffs_in_filtration_add (coeffs_in_filtration_const (hx l)) (coeffs_in_filtration_var hmono hBase4 c l)
  rw [F.as_sum, map_sum]
  refine coeffs_in_filtration_sum _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hProdBound := coeffs_in_filtration_prod hBase4 hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => coeffs_in_filtration_pow hBase4 hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (hIndexWeightEq b hb)
  exact coeffs_in_filtration_mono hmono (by omega) (coeffs_in_filtration_mul hmul (coeffs_in_filtration_const (hF b)) hProdBound)

end Expansion

private theorem weighted_span_bound_mono5 {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (evalSpace p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : WittWeightBound p K n w c a) :
    WittWeightBound p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def wittSpanSubgroup (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (evalSpace p K n w))
    (hZeroTerm : WittWeightBound p K n w 0 0)
    (hAddRelation : ∀ (c : ℕ) a b, WittWeightBound p K n w c a → WittWeightBound p K n w c b →
      WittWeightBound p K n w c (a + b) ∧ WittWeightBound p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | WittWeightBound p K n w e a}
  add_mem' ha hb := (hAddRelation e _ _ ha hb).1
  zero_mem' := weighted_span_bound_mono5 hmono (Nat.cast_nonneg e) hZeroTerm
  neg_mem' ha := (hAddRelation e _ _ ha ha).2

private theorem three_mul_quadratic_sum_le_fourth_power (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end FilteredWittTranslationReduction

open FilteredWittTranslationReduction in
theorem filtered_witt_translation_reduction : FilteredWittTranslationReduction := by
  intro hSpan hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx hIndexJ
  obtain ⟨hSpanBase, hSpanAux4, -, -, hint, hIntOne, hIntAux2, -⟩ := hSpan p K (m + 1) η S w
  have hZeroTerm : WittWeightBound p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := wittSpanSubgroup p K (m + 1) w hSpanBase hZeroTerm hIntOne
  have hmono : Monotone Φ := fun a b hab y hy =>
    weighted_span_bound_mono5 hSpanBase (by exact_mod_cast hab) hy
  have hBase4 : (1 : WittVector p S) ∈ Φ 0 := by
    change WittWeightBound p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => hIntAux2 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change WittWeightBound p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) hSpanAux4
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have hExp : ∀ i, coeffsInFiltration Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine translated_coeffs_in_filtration x hmono hBase4 hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have hVal2 : ∀ i, evalWittPolynomial p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [translated_coeff_zero_eq_eval, eval_map]
    rfl
  have h0 : ∀ l, (translatedWittCoordinates p ρ x l).coeff 0 = 0 ∧
      coeffsInFiltration Φ (c * k) (translatedWittCoordinates p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, coeffs_in_filtration_var hmono hBase4 _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [translatedWittCoordinates, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [hVal2 i, sub_self]
      · simp only [translatedWittCoordinates, Sum.elim_inr]
        refine coeffs_in_filtration_sub (hExp i) (coeffs_in_filtration_const ?_)
        rw [hVal2 i]
        exact hExp i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (translatedWittCoordinates p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have hDetAux4 : M.det = evalWittPolynomial p K x (jacobian5 ρ) := by
    have hBlockOneEq : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, translatedWittCoordinates, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, translatedWittCoordinates, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have hPowTwentyTwo : M.toBlocks₂₂ =
        (evalWittPolynomial p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, translatedWittCoordinates, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have hNonzero : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hNonzero, ↓reduceIte, sub_zero]
      rw [translated_linear_coeff_eq_pderiv, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, hBlockOneEq, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, hPowTwentyTwo, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', hFactor11⟩ := hIndexJ.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ hFactor11 (adjugate_entry_mem_filtration hmono hBase4 hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have hCardLeM : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hDetAux4, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (translatedWittCoordinates p ρ x) B hmono hBase4 hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB hCardLeM
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (three_mul_quadratic_sum_le_fourth_power c k)) ((hg l).2.1 a)

end ArithmeticCore.FixedDegree2
