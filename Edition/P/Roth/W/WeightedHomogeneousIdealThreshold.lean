/- Reading edition
Proves by induction on the sum of generator weights that two relatively prime weighted
homogeneous polynomials generate every sufficiently heavy homogeneous polynomial,
including high variable powers.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

variable {k : Type*} [Field k] {a b : ℕ}

private theorem weight_two_variables2 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (ArithmeticCore.Roth2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, ArithmeticCore.Roth2.wt]

def HighWeightIdealContainment (a b : ℕ) (f g : MvPolynomial (Fin 2) k) (wf real_weight_iff_rat_weight : ℕ) : Prop :=
  ∀ (n : ℕ) (h : MvPolynomial (Fin 2) k), h.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n →
    wf + real_weight_iff_rat_weight < n + a + b → h ∈ Ideal.span {f, g}

theorem HighWeightIdealContainment.symm {f g : MvPolynomial (Fin 2) k} {wf real_weight_iff_rat_weight : ℕ}
    (H : HighWeightIdealContainment a b f g wf real_weight_iff_rat_weight) : HighWeightIdealContainment a b g f real_weight_iff_rat_weight wf := by
  intro n h hh hn
  have := H n h hh (by omega)
  rwa [Set.pair_comm] at this

theorem high_weight_containment_of_unit {f g : MvPolynomial (Fin 2) k} {wf real_weight_iff_rat_weight : ℕ} (hu : IsUnit f) :
    HighWeightIdealContainment a b f g wf real_weight_iff_rat_weight := by
  intro n h _ _
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_pair.2 ⟨h * ↑u⁻¹, 0, by simp [mul_assoc]⟩

theorem HighWeightIdealContainment.mono {f g g' : MvPolynomial (Fin 2) k} {wf real_weight_iff_rat_weight : ℕ}
    (H : HighWeightIdealContainment a b f g' wf real_weight_iff_rat_weight) (hg' : g' ∈ Ideal.span {f, g}) : HighWeightIdealContainment a b f g wf real_weight_iff_rat_weight := by
  intro n h hh hn
  refine (Ideal.span_le.2 ?_) (H n h hh hn)
  exact Set.insert_subset_iff.2 ⟨Ideal.subset_span (Set.mem_insert _ _), Set.singleton_subset_iff.2 hg'⟩

private theorem weighted_component_eq_self {h : MvPolynomial (Fin 2) k} {n : ℕ}
    (hh : h.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n) :
    weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) n h = h := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rfl
  · by_contra hNonzero
    exact hd (hh (Ne.symm hNonzero))

private theorem weighted_component_mul_eq_zero_of_lt {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w) (hn : n < w) :
    weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) n (A * f) = 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).trans (by simp)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · exfalso
      have h1 := hf h0
      have h2 : Finsupp.weight (ArithmeticCore.Roth2.wt a b) d =
          Finsupp.weight (ArithmeticCore.Roth2.wt a b) x.1 + Finsupp.weight (ArithmeticCore.Roth2.wt a b) x.2 := by
        rw [← hx, map_add]
      omega
  · rfl

private theorem weighted_component_mul_of_le {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w) (hn : w ≤ n) :
    weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) n (A * f) =
      weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) (n - w) A * f := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (ArithmeticCore.Roth2.wt a b) d =
          Finsupp.weight (ArithmeticCore.Roth2.wt a b) x.1 + Finsupp.weight (ArithmeticCore.Roth2.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (ArithmeticCore.Roth2.wt a b) d =
          Finsupp.weight (ArithmeticCore.Roth2.wt a b) x.1 + Finsupp.weight (ArithmeticCore.Roth2.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_neg (by omega), zero_mul]

private theorem weighted_component_mul_mem_ideal {f A : MvPolynomial (Fin 2) k} {w n : ℕ} (I : Ideal (MvPolynomial (Fin 2) k))
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w) (hfI : f ∈ I) :
    weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) n (A * f) ∈ I := by
  by_cases hn : w ≤ n
  · rw [weighted_component_mul_of_le hf hn]
    exact I.mul_mem_left _ hfI
  · rw [weighted_component_mul_eq_zero_of_lt hf (by omega)]
    exact I.zero_mem

theorem HighWeightIdealContainment.mul_right2 {f g₁ g₂ : MvPolynomial (Fin 2) k} {wf w₁ w₂ : ℕ}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wf)
    (hg₁ : g₁.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w₁)
    (H₁ : HighWeightIdealContainment a b f g₁ wf w₁) (H₂ : HighWeightIdealContainment a b f g₂ wf w₂) :
    HighWeightIdealContainment a b f (g₁ * g₂) wf (w₁ + w₂) := by
  intro n h hh hn
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 (H₁ n h hh (by omega))
  have hsplit : h = weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) n (A * f) +
      weightedHomogeneousComponent (ArithmeticCore.Roth2.wt a b) n (B * g₁) := by
    rw [← map_add, hAB, weighted_component_eq_self hh]
  rw [hsplit]
  refine add_mem (weighted_component_mul_mem_ideal _ hf (Ideal.subset_span (Set.mem_insert _ _))) ?_
  by_cases hle : w₁ ≤ n
  · rw [weighted_component_mul_of_le hg₁ hle]
    obtain ⟨C, D, hCD⟩ := Ideal.mem_span_pair.1
      (H₂ (n - w₁) _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega))
    rw [← hCD]
    exact Ideal.mem_span_pair.2 ⟨C * g₁, D, by ring⟩
  · rw [weighted_component_mul_eq_zero_of_lt hg₁ (by omega)]
    exact Ideal.zero_mem _

private theorem X_zero_dvd_iff_support {φ : MvPolynomial (Fin 2) k} : X 0 ∣ φ ↔ ∀ e ∈ φ.support, e 0 ≠ 0 := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) k)) = X '' {0} := Set.image_singleton.symm
  rw [← Ideal.mem_span_singleton, hs, mem_ideal_span_X_image]
  simp

private theorem not_isUnit_X_zero : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) k) := by
  intro hu
  have := X_zero_dvd_iff_support.1 (isUnit_iff_dvd_one.1 hu) 0
    (by simp)
  simp at this

private theorem X_zero_dvd_sub_pure_term (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n) :
    X 0 ∣ φ - monomial (Finsupp.single (1 : Fin 2) (n / b)) (φ.coeff (Finsupp.single (1 : Fin 2) (n / b))) := by
  rw [X_zero_dvd_iff_support]
  intro e he h0
  rw [mem_support_iff, coeff_sub, coeff_monomial] at he
  have he1 : e = Finsupp.single (1 : Fin 2) (e 1) := by
    ext i
    fin_cases i <;> simp [h0]
  by_cases hed : Finsupp.single (1 : Fin 2) (n / b) = e
  · rw [if_pos hed, hed, sub_self] at he
    exact he rfl
  · rw [if_neg hed, sub_zero] at he
    have hw := hφ he
    rw [weight_two_variables2, h0, zero_mul, zero_add] at hw
    have h1 : e 1 = n / b := by rw [← hw, Nat.mul_div_cancel _ hb]
    apply hed
    rw [he1, h1]

private theorem pure_coeff_ne_zero_of_not_dvd (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n) (h : ¬ X 0 ∣ φ) :
    φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0 := by
  intro h0
  apply h
  have := X_zero_dvd_sub_pure_term hb hφ
  rwa [h0, monomial_zero, sub_zero] at this

private theorem div_mul_eq_of_pure_coeff_ne_zero {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n) (hc : φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0) :
    n / b * b = n := by
  have := hφ hc
  rw [weight_two_variables2] at this
  simpa using this

private theorem X_zero_weighted_homogeneous :
    (X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) a :=
  isWeightedHomogeneous_monomial _ _ _ (by rw [weight_two_variables2]; simp)

private theorem homogeneous_of_X_zero_mul2 {g₁ : MvPolynomial (Fin 2) k} {w : ℕ}
    (h : (X 0 * g₁).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w) :
    g₁.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (w - a) ∧ (g₁ ≠ 0 → a ≤ w) := by
  have key : ∀ d, g₁.coeff d ≠ 0 → Finsupp.weight (ArithmeticCore.Roth2.wt a b) d + a = w := by
    intro d hd
    have hNonzero : (X 0 * g₁).coeff (d + Finsupp.single (0 : Fin 2) 1) ≠ (0 : k) := by rwa [mul_comm, coeff_mul_X]
    have hw := h hNonzero
    rw [map_add, weight_two_variables2 (d := Finsupp.single (0 : Fin 2) 1)] at hw
    simpa using hw
  refine ⟨?_, fun hNonzero => ?_⟩
  · intro d hd
    have := key d hd
    omega
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 hNonzero
    have := key d hd
    omega

private theorem is_weighted_homogeneous_sub2 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h₁ : φ.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n) (h₂ : ψ.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n) :
    (φ - ψ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) n := by
  intro d hd
  rw [coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact h₂ hd
  · exact h₁ h

theorem high_weight_containment_X_zero (hb : 0 < b) {f : MvPolynomial (Fin 2) k} {wf : ℕ}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wf) (hNotDvd7 : ¬ X 0 ∣ f) :
    HighWeightIdealContainment a b f (X 0) wf a := by
  intro n h hh hn
  obtain ⟨q, hq⟩ := X_zero_dvd_sub_pure_term hb hh
  obtain ⟨r, hr⟩ := X_zero_dvd_sub_pure_term hb hf
  have hc := pure_coeff_ne_zero_of_not_dvd hb hf hNotDvd7
  have hmf := div_mul_eq_of_pure_coeff_ne_zero hf hc
  have hmem : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) ∈
      Ideal.span {f, X 0} := by
    by_cases h0 : h.coeff (Finsupp.single (1 : Fin 2) (n / b)) = 0
    · rw [h0, monomial_zero]
      exact Ideal.zero_mem _
    · have hnb := div_mul_eq_of_pure_coeff_ne_zero hh h0
      have hle : wf / b ≤ n / b := by
        by_contra hlt
        push_neg at hlt
        have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul, hnb, hmf] at this
        omega
      have hM : monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) = f - X 0 * r := by
        rw [← hr]
        ring
      have hsplit : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) =
          monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
              (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) *
            monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := by
        rw [monomial_mul, ← Finsupp.single_add, Nat.sub_add_cancel hle, div_mul_cancel₀ _ hc]
      have key : monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * f +
          -(monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * r) * X 0 ∈
          Ideal.span {f, X 0} := Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
      convert key using 1
      rw [hsplit, hM]
      ring
  rw [sub_eq_iff_eq_add.1 hq]
  refine add_mem ?_ hmem
  rw [mul_comm]
  exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem containment_step_of_X_zero_dvd (hb : 0 < b) {f g g₁ : MvPolynomial (Fin 2) k} {wf real_weight_iff_rat_weight : ℕ}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wf) (hg : g.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) real_weight_iff_rat_weight)
    (hfg : IsRelPrime f g) (hNotDvd7 : ¬ X 0 ∣ f) (hg₁ : g = X 0 * g₁)
    (IH : a ≤ real_weight_iff_rat_weight → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (real_weight_iff_rat_weight - a) →
      IsRelPrime f g₂ → HighWeightIdealContainment a b f g₂ wf (real_weight_iff_rat_weight - a)) :
    HighWeightIdealContainment a b f g wf real_weight_iff_rat_weight := by
  subst hg₁
  obtain ⟨h₁, h₂⟩ := homogeneous_of_X_zero_mul2 hg
  by_cases h0 : g₁ = 0
  · subst h0
    exact high_weight_containment_of_unit (hfg dvd_rfl (by rw [mul_zero]; exact dvd_zero f))
  have hle := h₂ h0
  have H := HighWeightIdealContainment.mul_right2 hf X_zero_weighted_homogeneous (high_weight_containment_X_zero hb hf hNotDvd7)
    (IH hle g₁ h₁ fun d hd₁ hd₂ => hfg hd₁ (dvd_mul_of_dvd_right hd₂ _))
  rwa [Nat.add_sub_cancel' hle] at H

theorem containment_step_of_neither_dvd (hb : 0 < b) {f g : MvPolynomial (Fin 2) k} {wf real_weight_iff_rat_weight : ℕ}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wf) (hg : g.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) real_weight_iff_rat_weight)
    (hfg : IsRelPrime f g) (hNotDvd7 : ¬ X 0 ∣ f) (hNondegenerate5 : ¬ X 0 ∣ g) (hle : wf ≤ real_weight_iff_rat_weight)
    (IH : a ≤ real_weight_iff_rat_weight → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (real_weight_iff_rat_weight - a) →
      IsRelPrime f g₂ → HighWeightIdealContainment a b f g₂ wf (real_weight_iff_rat_weight - a)) :
    HighWeightIdealContainment a b f g wf real_weight_iff_rat_weight := by
  have hc := pure_coeff_ne_zero_of_not_dvd hb hf hNotDvd7
  have he := pure_coeff_ne_zero_of_not_dvd hb hg hNondegenerate5
  have hmf := div_mul_eq_of_pure_coeff_ne_zero hf hc
  have hng := div_mul_eq_of_pure_coeff_ne_zero hg he
  have hmn : wf / b ≤ real_weight_iff_rat_weight / b := Nat.div_le_div_right hle
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 2) k, t = monomial (Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b - wf / b))
      (g.coeff (Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := ⟨_, rfl⟩
  have hTHomog : t.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (real_weight_iff_rat_weight - wf) := by
    have hw : (real_weight_iff_rat_weight / b - wf / b) * b = real_weight_iff_rat_weight - wf := by rw [Nat.sub_mul, hng, hmf]
    rw [ht]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [weight_two_variables2]; simpa using hw)
  have htf : (t * f).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) real_weight_iff_rat_weight := by
    have := hTHomog.mul hf
    rwa [Nat.sub_add_cancel hle] at this
  obtain ⟨g', hg'⟩ : ∃ g' : MvPolynomial (Fin 2) k, g' = g - t * f := ⟨_, rfl⟩
  have hGHomog : g'.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) real_weight_iff_rat_weight := hg' ▸ is_weighted_homogeneous_sub2 hg htf
  have hCoeffZero : g'.coeff (Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b)) = 0 := by
    have hs : Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b) =
        Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b - wf / b) + Finsupp.single (1 : Fin 2) (wf / b) := by
      rw [← Finsupp.single_add, Nat.sub_add_cancel hmn]
    have key : (t * f).coeff (Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b)) = g.coeff (Finsupp.single (1 : Fin 2) (real_weight_iff_rat_weight / b)) := by
      rw [ht, hs, coeff_monomial_mul, ← hs, div_mul_cancel₀ _ hc]
    rw [hg', coeff_sub, key, sub_self]
  have hgt : g = g' + t * f := by rw [hg']; ring
  by_cases hg0 : g' = 0
  · exact high_weight_containment_of_unit (hfg dvd_rfl ⟨t, by rw [hgt, hg0, zero_add, mul_comm]⟩)
  obtain ⟨q, hq⟩ : X 0 ∣ g' := by
    have := X_zero_dvd_sub_pure_term hb hGHomog
    rwa [hCoeffZero, monomial_zero, sub_zero] at this
  have hrel : IsRelPrime f g' := fun d hd₁ hd₂ =>
    hfg hd₁ (by rw [hgt]; exact dvd_add hd₂ (dvd_mul_of_dvd_right hd₁ t))
  refine (containment_step_of_X_zero_dvd hb hf hGHomog hrel hNotDvd7 hq IH).mono ?_
  rw [hg']
  exact Ideal.mem_span_pair.2 ⟨-t, 1, by ring⟩

theorem high_weight_containment_of_rel_prime (ha : 0 < a) (hb : 0 < b) :
    ∀ (N : ℕ) (f g : MvPolynomial (Fin 2) k) (wf real_weight_iff_rat_weight : ℕ), wf + real_weight_iff_rat_weight = N →
      f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wf → g.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) real_weight_iff_rat_weight →
      IsRelPrime f g → HighWeightIdealContainment a b f g wf real_weight_iff_rat_weight := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro f g wf real_weight_iff_rat_weight hN hf hg hfg
  have IH' : ∀ (f' g' : MvPolynomial (Fin 2) k) (wf' wgPrime : ℕ), wf' + wgPrime < N →
      f'.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wf' → g'.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wgPrime →
      IsRelPrime f' g' → HighWeightIdealContainment a b f' g' wf' wgPrime :=
    fun f' g' wf' wgPrime hlt => IH _ hlt f' g' wf' wgPrime rfl
  by_cases hNotDvd7 : X 0 ∣ f
  · obtain ⟨f₁, hf₁⟩ := hNotDvd7
    have hNondegenerate5 : ¬ X 0 ∣ g := fun hd => not_isUnit_X_zero (hfg ⟨f₁, hf₁⟩ hd)
    exact (containment_step_of_X_zero_dvd hb hg hf hfg.symm hNondegenerate5 hf₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
  by_cases hNondegenerate5 : X 0 ∣ g
  · obtain ⟨g₁, hg₁⟩ := hNondegenerate5
    exact containment_step_of_X_zero_dvd hb hf hg hfg hNotDvd7 hg₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  rcases le_total wf real_weight_iff_rat_weight with hle | hle
  · exact containment_step_of_neither_dvd hb hf hg hfg hNotDvd7 hNondegenerate5 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  · exact (containment_step_of_neither_dvd hb hg hf hfg.symm hNondegenerate5 hNotDvd7 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm

theorem variable_power_bezout_identity : VariablePowerBezoutIdentity := by
  intro p _ a b wf real_weight_iff_rat_weight K f g i ha hb _ hf hg hfg hK
  have hX : (X i ^ K : BivariatePolynomial p).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (ArithmeticCore.Roth2.wt a b i * K) := by
    rw [X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [weight_two_variables2]; fin_cases i <;> simp [ArithmeticCore.Roth2.wt, mul_comm])
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1
    (high_weight_containment_of_rel_prime ha hb _ f g wf real_weight_iff_rat_weight rfl hf hg hfg _ _ hX hK)
  exact ⟨A, B, hAB.symm⟩

end ArithmeticCore.Roth2.MonicPolynomialData
