/- Reading edition
Develops low-degree coefficient congruences, expresses Taylor expansions of ideal powers
through products of generators, and derives weighted coefficient bounds assuming a
multiplication estimate.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields.TaylorCongruences
open NumberField Module MvPolynomial

section RingSections
variable {R : Type} [CommRing R] {r : ℕ}

theorem congr_iff_sub_congr_zero {m : ℕ} {η η' : MvPolynomial (Fin r) R} : congrBelowDegree m η η' ↔ congrBelowDegree m (η - η') 0
    := by
  unfold congrBelowDegree
  simp [sub_eq_zero]

theorem congrBelowDegree.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : congrBelowDegree m η η') (h' : congrBelowDegree m
    η' η'') :
    congrBelowDegree m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)

theorem congrBelowDegree.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : congrBelowDegree m η η') : congrBelowDegree m η' η :=
  fun μ hμ => (h μ hμ).symm

theorem congrBelowDegree.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : congrBelowDegree m η η') (hk : k ≤ m) :
    congrBelowDegree k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)

theorem congrBelowDegree.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : congrBelowDegree m α β) (h' : congrBelowDegree m γ ε) :
    congrBelowDegree m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem congrBelowDegree.sum2 {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, congrBelowDegree m (α i) (β i)) : congrBelowDegree m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ

theorem congrBelowDegree.const_mul3 {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : congrBelowDegree m α β) :
    congrBelowDegree m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]

theorem mul_congr_zero_of_congr_zero {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : congrBelowDegree m α 0) (h' : congrBelowDegree k β
    0) :
    congrBelowDegree (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]

theorem congrBelowDegree.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : congrBelowDegree (m + 1) α β) (h0 :
    congrBelowDegree m α 0)
    (h' : congrBelowDegree (k + 1) α' β') (hCongrZero : congrBelowDegree k α' 0) : congrBelowDegree (m + k + 1) (α * α') (β * β') := by
  have hβ : congrBelowDegree m β 0 := congrBelowDegree.trans' (congrBelowDegree.symm' (congrBelowDegree.mono h (Nat.le_succ m))) h0
  rw [congr_iff_sub_congr_zero] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := mul_congr_zero_of_congr_zero h hCongrZero
  have h2 := mul_congr_zero_of_congr_zero hβ h'
  have h3 := congrBelowDegree.add (congrBelowDegree.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (congrBelowDegree.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3

theorem congrBelowDegree.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : congrBelowDegree (k + 1) α β) (h0 : congrBelowDegree k α
    0) (n : ℕ) :
    congrBelowDegree (n * k + 1) (α ^ n) (β ^ n) ∧ congrBelowDegree (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨congrBelowDegree.mul ih.1 ih.2 h h0, mul_congr_zero_of_congr_zero ih.2 h0⟩

theorem congrBelowDegree.prod_pow2 {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, congrBelowDegree 2 (α i) (β i)) (h0 : ∀ i ∈ t, congrBelowDegree 1 (α i) 0) :
    congrBelowDegree (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      congrBelowDegree (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := congrBelowDegree.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨congrBelowDegree.mul hp.1 hp.2 ih'.1 ih'.2, mul_congr_zero_of_congr_zero hp.2 ih'.2⟩

theorem congr_homogeneous_part_of_vanishing {a : ℕ} {η : MvPolynomial (Fin r) R} (h : congrBelowDegree a η 0) :
    congrBelowDegree (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hNe
      exact ite_eq_right_iff.mpr fun h => absurd h hNe
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩

end RingSections

section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
theorem subst_taylor_congr_constant (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    congrBelowDegree 1 (taylorExpansion s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold taylorExpansion
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [NumberField F] in
theorem subst_taylor_hom_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorExpansion s (P + Q) = taylorExpansion s P + taylorExpansion s Q := map_add _ P Q

omit [NumberField F] in
theorem subst_taylor_hom_mul (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorExpansion s (P * Q) = taylorExpansion s P * taylorExpansion s Q := map_mul _ P Q

omit [NumberField F] in
theorem subst_taylor_sum {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    taylorExpansion s (∑ i ∈ t, P i) = ∑ i ∈ t, taylorExpansion s (P i) := map_sum _ P t

omit [NumberField F] in
theorem subst_taylor_prod_pow {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : taylorExpansion s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, taylorExpansion s (P i) ^ n i := by
  simp only [taylorExpansion, map_prod, map_pow]

omit [NumberField F] in
theorem subst_taylor_hom_prod {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    taylorExpansion s (∏ i ∈ t, P i) = ∏ i ∈ t, taylorExpansion s (P i) := map_prod _ P t

omit [NumberField F] in
theorem subst_taylor_ideal_pow_congr_sum {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      congrBelowDegree (n + 1) (taylorExpansion s x) (∑ f, C (q f) * taylorExpansion s (∏ k, κ (f k))) := by
  classical
  have hKappaOrder : ∀ j, congrBelowDegree 1 (taylorExpansion s (κ j)) 0 := fun j => by
    have h := subst_taylor_congr_constant s (κ j)
    rwa [hκ j, map_zero] at h
  have hZeroCase : ∀ α : MvPolynomial (Fin r) (𝓞 F), congrBelowDegree 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have hMonomial : ∀ (i : ℕ) (f : Fin i → ι), congrBelowDegree i (taylorExpansion s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hZeroCase _
    | succ i ih =>
      intro f
      have h := mul_congr_zero_of_congr_zero (hKappaOrder (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, taylorExpansion, map_mul] using h
  have hSum : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      congrBelowDegree i (∑ f, C (q f) * taylorExpansion s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := congrBelowDegree.sum2 (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * taylorExpansion s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using mul_congr_zero_of_congr_zero (hZeroCase (C (q f))) (hMonomial i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      congrBelowDegree (n + 1) (taylorExpansion s x) (∑ f, C (q f) * taylorExpansion s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [taylorExpansion] using subst_taylor_congr_constant s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := congrBelowDegree.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [taylorExpansion, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * taylorExpansion s (κ j) with hADef
    set sumPoly : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * taylorExpansion s (∏ k, κ (f k)) with hBDef
    have hA : congrBelowDegree 2 (taylorExpansion s (∑ j, c j * κ j)) A := by
      have h := congrBelowDegree.sum2 (m := 2) (Finset.univ : Finset ι)
        (α := fun j => taylorExpansion s (c j) * taylorExpansion s (κ j))
        (β := fun j => C (aeval s (c j)) * taylorExpansion s (κ j))
        (fun j _ => congrBelowDegree.mul (m := 0) (k := 1) (subst_taylor_congr_constant s (c j)) (hZeroCase _)
          (fun μ _ => rfl) (hKappaOrder j))
      rw [hADef]
      simpa only [taylorExpansion, map_sum, map_mul] using h
    have hA2 : congrBelowDegree 1 A 0 := by
      have h := congrBelowDegree.sum2 (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * taylorExpansion s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using mul_congr_zero_of_congr_zero (hZeroCase (C (aeval s (c j)))) (hKappaOrder
            j))
      rw [hADef]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : congrBelowDegree 1 (taylorExpansion s (∑ j, c j * κ j)) 0 := congrBelowDegree.trans' (congrBelowDegree.mono hA (by
        norm_num)) hA2
    have hx0 : congrBelowDegree i (taylorExpansion s x) 0 := congrBelowDegree.trans' (congrBelowDegree.mono hq (Nat.le_succ i)) (hSum i q)
    have h := congrBelowDegree.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * sumPoly = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * taylorExpansion s (∏ k, κ (g k)) := by
      rw [hADef, hBDef, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        taylorExpansion, map_mul]
      ring
    rw [← hsum]
    simpa only [taylorExpansion, map_mul] using h

end Taylor


section Bounds
variable {r : ℕ} {ℓ : ℝ}

theorem hasWeightedPolynomialBound.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : hasWeightedPolynomialBound ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : hasWeightedPolynomialBound ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

theorem hasWeightedPolynomialBound.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : hasWeightedPolynomialBound ℓ k P B)
    (h' : hasWeightedPolynomialBound ℓ k P' B') : hasWeightedPolynomialBound ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)

theorem hasWeightedPolynomialBound.sum2 {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, hasWeightedPolynomialBound ℓ k (P i) (B i)) : hasWeightedPolynomialBound ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact hasWeightedPolynomialBound.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))

theorem weighted_coeff_bound_one2 : hasWeightedPolynomialBound (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp

theorem hasWeightedPolynomialBound.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), hasWeightedPolynomialBound ℓ k P B → hasWeightedPolynomialBound ℓ k'
        P' B' →
      hasWeightedPolynomialBound ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : hasWeightedPolynomialBound ℓ k p b) (n : ℕ) :
    hasWeightedPolynomialBound ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (weighted_coeff_bound_one2 (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine hasWeightedPolynomialBound.mono h1 (le_of_eq (by ring)) ?_
    have hKRNonneg : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg hKRNonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem hasWeightedPolynomialBound.prod_pow2
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), hasWeightedPolynomialBound ℓ k P B → hasWeightedPolynomialBound ℓ k'
        P' B' →
      hasWeightedPolynomialBound ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, hasWeightedPolynomialBound ℓ k (p i) b) :
    hasWeightedPolynomialBound ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (weighted_coeff_bound_one2 (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := hasWeightedPolynomialBound.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine hasWeightedPolynomialBound.mono h1 (le_of_eq (by ring)) ?_
      have hKRNonneg : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg hKRNonneg hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]

end Bounds

end ArithmeticCore.NumberFields.TaylorCongruences
