/- Reading edition
Uses contraction in the variable ideal and weighted coefficient estimates to construct
bounded polynomial approximations satisfying a linear identity and higher order
congruences.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem house_zero4 : house (0 : F) = 0 := by simp [house]

private theorem house_one3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private theorem house_neg3 (x : F) : house (-x) = house x := by simp [house]

private theorem weightedHouse_eq_sum_of_support_subset {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    weightedHouseSum ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold weightedHouseSum
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, house_zero4, zero_mul]

private theorem weightedHouse_nonneg (η : MvPolynomial (Fin r) F) : 0 ≤ weightedHouseSum ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private theorem weightedHouse_zero : weightedHouseSum ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [weightedHouseSum]

private theorem weightedHouse_add_le (η η' : MvPolynomial (Fin r) F) :
    weightedHouseSum ℓ (η + η') ≤ weightedHouseSum ℓ η + weightedHouseSum ℓ η' := by
  classical
  rw [weightedHouse_eq_sum_of_support_subset ℓ (s := η.support ∪ η'.support) support_add,
    weightedHouse_eq_sum_of_support_subset ℓ (s := η.support ∪ η'.support) Finset.subset_union_left,
    weightedHouse_eq_sum_of_support_subset ℓ (s := η.support ∪ η'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

private theorem weightedHouse_neg (η : MvPolynomial (Fin r) F) : weightedHouseSum ℓ (-η) = weightedHouseSum ℓ η := by
  simp [weightedHouseSum, house_neg3]

private theorem weightedHouse_sum_le {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    weightedHouseSum ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, weightedHouseSum ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [weightedHouse_zero]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (weightedHouse_add_le ℓ _ _).trans (add_le_add le_rfl ih)

private theorem weightedHouse_monomial (μ : Fin r →₀ ℕ) (c : F) :
    weightedHouseSum ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [weightedHouse_eq_sum_of_support_subset ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem weightedHouse_mul_le (η η' : MvPolynomial (Fin r) F) :
    weightedHouseSum ℓ (η * η') ≤ weightedHouseSum ℓ η * weightedHouseSum ℓ η' := by
  have hProd11 : η * η' = ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
      monomial (μ + ν) (η.coeff μ * η'.coeff ν) := by
    conv_lhs => rw [η.as_sum, η'.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  calc weightedHouseSum ℓ (η * η')
      ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          weightedHouseSum ℓ (monomial (μ + ν) (η.coeff μ * η'.coeff ν)) := by
        rw [hProd11]
        exact (weightedHouse_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ _ => weightedHouse_sum_le ℓ _ _)
    _ ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house (η.coeff μ) * Real.exp (ℓ * μ.degree) *
            (house (η'.coeff ν) * Real.exp (ℓ * ν.degree)) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [weightedHouse_monomial, map_add, Nat.cast_add, mul_add, Real.exp_add]
        calc house (η.coeff μ * η'.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
            ≤ house (η.coeff μ) * house (η'.coeff ν) *
                (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
              mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
          _ = _ := by ring
    _ = weightedHouseSum ℓ η * weightedHouseSum ℓ η' := by rw [weightedHouseSum, weightedHouseSum, Finset.sum_mul_sum]

private theorem weightedHouse_C (c : F) : weightedHouseSum ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, weightedHouse_monomial]
  simp

private theorem weightedHouse_X (i : Fin r) : weightedHouseSum ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change weightedHouseSum ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [weightedHouse_monomial, Finsupp.degree_single, house_one3]
  simp

private theorem weightedHouse_one : weightedHouseSum ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, weightedHouse_C, house_one3]

private theorem weightedHouse_pow_le (η : MvPolynomial (Fin r) F) (n : ℕ) :
    weightedHouseSum ℓ (η ^ n) ≤ weightedHouseSum ℓ η ^ n := by
  induction n with
  | zero => simp [weightedHouse_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weightedHouse_mul_le ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (weightedHouse_nonneg ℓ _))

private theorem weightedHouse_prod_le {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    weightedHouseSum ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, weightedHouseSum ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [weightedHouse_one]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (weightedHouse_mul_le ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (weightedHouse_nonneg ℓ _))

private theorem weightedHouse_aeval_le_quadratic {p : MvPolynomial (Fin r) F} {z : Fin r → MvPolynomial (Fin r) F}
    {B ρ : ℝ} (hB : ∀ μ, house (p.coeff μ) ≤ B) (hRhoNonneg12 : 0 ≤ ρ) (hRhoLe15 : ρ ≤ 1)
    (hz : ∀ i, weightedHouseSum ℓ (z i) ≤ ρ) (hDegSum2 : ∀ μ ∈ p.support, 2 ≤ μ.degree) :
    weightedHouseSum ℓ (aeval z p) ≤ p.support.card * (B * ρ ^ 2) := by
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine (weightedHouse_sum_le ℓ _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  refine (weightedHouse_mul_le ℓ _ _).trans ?_
  rw [weightedHouse_C]
  have hProd11 : weightedHouseSum ℓ (∏ i, z i ^ μ i) ≤ ρ ^ 2 := by
    refine (weightedHouse_prod_le ℓ _ _).trans ?_
    calc ∏ i, weightedHouseSum ℓ (z i ^ μ i) ≤ ∏ i, ρ ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => weightedHouse_nonneg ℓ _) fun i _ =>
            (weightedHouse_pow_le ℓ _ _).trans (pow_le_pow_left₀ (weightedHouse_nonneg ℓ _) (hz i) _)
      _ = ρ ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hRhoNonneg12 hRhoLe15 (hDegSum2 μ hμ)
  exact mul_le_mul (hB μ) hProd11 (weightedHouse_nonneg ℓ _) ((house_nonneg _).trans (hB μ))

end Norm

private theorem card_support_le_of_total_degree_lt {R : Type} [CommRing R] {r m : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree < m) : (p.support.card : ℝ) ≤ (m : ℝ) ^ r := by
  have h : p.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => ?_)
      (fun μ _ ν _ hμν => DFunLike.coe_injective hμν)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 : μ.degree ≤ p.totalDegree := le_totalDegree hμ
    exact (Finsupp.le_degree i μ).trans_lt (h1.trans_lt hp)
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h

section Ideals
variable {F : Type} [Field F] {r : ℕ}

private theorem constantCoeff_eq_zero_of_mem_span_X {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)

private theorem aeval_mem_span_of_mem_span_X {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

private theorem aeval_sub_aeval_mem_span_sub {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem aeval_sub_mem_mul_span_of_mem_sq {S : Type} [CommRing S] [Algebra F S] {I : Ideal S}
    (u v : Fin r → S) (hu : ∀ i, u i ∈ I) (hWitness : ∀ i, v i ∈ I) {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X) ^ 2) :
    aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v)) := by
  have hI : ∀ z : Fin r → S, (∀ i, z i ∈ I) → Ideal.span (Set.range z) ≤ I :=
    fun z hz => Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)
  rw [sq] at hp
  refine Submodule.mul_induction_on
    (C := fun p => aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v))) hp
    (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have e : aeval u (a * b) - aeval v (a * b) =
        aeval u b * (aeval u a - aeval v a) + aeval v a * (aeval u b - aeval v b) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul (hI u hu (aeval_mem_span_of_mem_span_X u hb)) (aeval_sub_aeval_mem_span_sub u v a))
      (Ideal.mul_mem_mul (hI v hWitness (aeval_mem_span_of_mem_span_X v ha)) (aeval_sub_aeval_mem_span_sub u v b))
  · simpa only [map_add, add_sub_add_comm] using add_mem ha hb

private theorem mem_span_X_sq_of_order_two {p : MvPolynomial (Fin r) F} (hp : congrBelowDegree 2 p 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ 2 := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have hDegSum2 : 2 ≤ μ.degree := by
    by_contra h
    exact (mem_support_iff.mp hμ) (by simpa using hp μ (by omega))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hmem : μ.prod (fun n e => (X n : MvPolynomial (Fin r) F) ^ e) ∈
      Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ μ.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right hDegSum2 hmem

private theorem le_of_le_sup_mul_of_pow_le {S : Type} [CommRing S] {K M E : Ideal S} {m : ℕ}
    (h : E ≤ K ⊔ M * E) (hm : M ^ m ≤ K) : E ≤ K := by
  have key : ∀ k : ℕ, E ≤ K ⊔ M ^ k * E := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact le_sup_right
    | succ k ih =>
      have h1 : M * E ≤ M * (K ⊔ M ^ k * E) := Ideal.mul_mono_right ih
      have h2 : M * (K ⊔ M ^ k * E) ≤ K ⊔ M ^ (k + 1) * E := by
        rw [Ideal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right Ideal.mul_le_right _
      exact h.trans (sup_le le_sup_left (h1.trans h2))
  have h3 : M ^ m * E ≤ K := le_trans Ideal.mul_le_left hm
  exact (key m).trans (sup_le le_rfl h3)

private def implicitStep (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)

private def implicitIterate (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => implicitStep i₁ i₂ α h (implicitIterate i₁ i₂ α h k)

variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}

private theorem implicitStep_mem_span_X (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {z : Fin r → MvPolynomial (Fin r) F} (hz : ∀ i, z i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    implicitStep i₁ i₂ α h z i ∈ Ideal.span (Set.range X) := by
  have hM : ∀ j, aeval z (h j) ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
      (aeval_mem_span_of_mem_span_X z (Ideal.pow_le_self two_ne_zero (hh j)))
  unfold implicitStep
  split_ifs
  · exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨i₂, rfl⟩) (hM i₂))
  · exact neg_mem (hM i)

private theorem implicitStep_sub_mem_mul_span (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {u v : Fin r → MvPolynomial (Fin r) F} (hu : ∀ i, u i ∈ Ideal.span (Set.range X))
    (hWitness : ∀ i, v i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    implicitStep i₁ i₂ α h u i - implicitStep i₁ i₂ α h v i ∈
      Ideal.span (Set.range X) * Ideal.span (Set.range (u - v)) := by
  unfold implicitStep
  split_ifs
  · rw [← mul_sub, add_sub_add_left_eq_sub]
    exact Ideal.mul_mem_left _ _ (aeval_sub_mem_mul_span_of_mem_sq u v hu hWitness (hh i₂))
  · rw [show -aeval u (h i) - -aeval v (h i) = -(aeval u (h i) - aeval v (h i)) by ring]
    exact neg_mem (aeval_sub_mem_mul_span_of_mem_sq u v hu hWitness (hh i))

private theorem implicitIterate_mem_span_X (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    implicitIterate i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [implicitIterate]
  | succ k ih => exact implicitStep_mem_span_X hh ih i

private theorem implicitIterate_sub_succ_mem_pow (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) :
    ∀ i, implicitIterate i₁ i₂ α h k i - implicitIterate i₁ i₂ α h (k + 1) i ∈
      Ideal.span (Set.range X) ^ (k + 1) := by
  induction k with
  | zero =>
    intro i
    simp only [implicitIterate, Pi.zero_apply, zero_sub, zero_add, pow_one]
    exact neg_mem (implicitStep_mem_span_X hh (fun _ => zero_mem _) i)
  | succ k ih =>
    intro i
    change implicitStep i₁ i₂ α h (implicitIterate i₁ i₂ α h k) i -
      implicitStep i₁ i₂ α h (implicitIterate i₁ i₂ α h (k + 1)) i ∈ _
    have hSpanEq : Ideal.span (Set.range (implicitIterate i₁ i₂ α h k - implicitIterate i₁ i₂ α h (k + 1)))
        ≤ Ideal.span (Set.range X) ^ (k + 1) :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ih j)
    rw [pow_succ']
    exact Ideal.mul_mono_right hSpanEq
      (implicitStep_sub_mem_mul_span hh (implicitIterate_mem_span_X hh k) (implicitIterate_mem_span_X hh (k + 1)) i)

private theorem implicitIterate_linear_identity (hNonzero : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * implicitIterate i₁ i₂ α h (k + 1) i₁ + implicitIterate i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * implicitStep i₁ i₂ α h _ i₁ + implicitStep i₁ i₂ α h _ i₂ = X i₂
  simp only [implicitStep, hNonzero.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring

private theorem implicitIterate_residual_mem_pow (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (m : ℕ)
    {i : Fin r} (hi : i ≠ i₁) :
    implicitIterate i₁ i₂ α h (m + 1) i + aeval (implicitIterate i₁ i₂ α h (m + 1)) (h i) ∈
      Ideal.span (Set.range X) ^ m := by
  have hsub := implicitIterate_sub_succ_mem_pow hh (i₁ := i₁) (i₂ := i₂) (α := α) (m + 1) i
  have e : implicitIterate i₁ i₂ α h (m + 1 + 1) i = -aeval (implicitIterate i₁ i₂ α h (m + 1)) (h i) := by
    change implicitStep i₁ i₂ α h _ i = _
    simp only [implicitStep, hi, ↓reduceIte]
  rw [e, sub_neg_eq_add] at hsub
  exact Ideal.pow_le_pow_right (by omega) hsub

private theorem shift_sub_iterate_mem_sup_pow (hNonzero : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (hA7 : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - implicitIterate i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := implicitIterate i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have hySpan : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have hyDiffMem : ∀ j, y j - implicitStep i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - implicitStep i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, implicitStep, ↓reduceIte, hA7, map_zero, zero_mul, sub_zero]
        linear_combination (-(X i₁ : MvPolynomial (Fin r) F)) * hC
      rw [e]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨i₂, hNonzero.symm, rfl⟩)))
    · have e : y j - implicitStep i₁ i₂ (a i₂) h y j = G j := by
        rw [hG j]
        simp only [hy, implicitStep, hj, ↓reduceIte, sub_neg_eq_add]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hxK : ∀ j, x j - implicitStep i₁ i₂ (a i₂) h x j ∈ K := fun j =>
    Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) (implicitIterate_sub_succ_mem_pow hh (m + 1) j))
  have hE : Ideal.span (Set.range (y - x)) ≤ K ⊔ Ideal.span (Set.range X) *
      Ideal.span (Set.range (y - x)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have e : (y - x) j = (y j - implicitStep i₁ i₂ (a i₂) h y j) -
        (x j - implicitStep i₁ i₂ (a i₂) h x j) +
        (implicitStep i₁ i₂ (a i₂) h y j - implicitStep i₁ i₂ (a i₂) h x j) := by
      simp only [Pi.sub_apply]; ring
    rw [SetLike.mem_coe, e]
    exact add_mem (Ideal.mem_sup_left (sub_mem (hyDiffMem j) (hxK j)))
      (Ideal.mem_sup_right (implicitStep_sub_mem_mul_span hh hySpan (implicitIterate_mem_span_X hh (m + 1)) j))
  exact le_of_le_sup_mul_of_pow_le hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)

end Ideals

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem weightedHouse_implicitIterate_le {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
    {A ρ : ℝ} (hα : house α⁻¹ ≤ Real.exp (-A)) (hA : 0 ≤ A) (hρ : ρ = 2 * Real.exp (ℓ - A))
    (hh : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, weightedHouseSum ℓ (z i) ≤ ρ) →
      ∀ i, weightedHouseSum ℓ (aeval z (h i)) ≤ ρ / 2) (k : ℕ) (i : Fin r) :
    weightedHouseSum ℓ (implicitIterate i₁ i₂ α h k i) ≤ ρ := by
  have hRhoNonneg12 : 0 ≤ ρ := by rw [hρ]; positivity
  induction k generalizing i with
  | zero => simp [implicitIterate, weightedHouse_zero, hRhoNonneg12]
  | succ k ih =>
    have hk := hh _ ih
    change weightedHouseSum ℓ (implicitStep i₁ i₂ α h (implicitIterate i₁ i₂ α h k) i) ≤ ρ
    unfold implicitStep
    split_ifs
    · have hA1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-A) * (ρ / 2) ≤ 1 * (ρ / 2) :=
        mul_le_mul_of_nonneg_right hA1 (by linarith)
      calc weightedHouseSum ℓ (C α⁻¹ * (X i₂ + aeval (implicitIterate i₁ i₂ α h k) (h i₂)))
          ≤ house α⁻¹ * (Real.exp ℓ + ρ / 2) := by
            refine (weightedHouse_mul_le ℓ _ _).trans ?_
            rw [weightedHouse_C]
            refine mul_le_mul_of_nonneg_left ((weightedHouse_add_le ℓ _ _).trans ?_) (house_nonneg _)
            rw [weightedHouse_X]
            linarith [hk i₂]
        _ ≤ Real.exp (-A) * (Real.exp ℓ + ρ / 2) :=
            mul_le_mul_of_nonneg_right hα (by linarith [Real.exp_pos ℓ])
        _ = Real.exp (ℓ - A) + Real.exp (-A) * (ρ / 2) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ρ := by linarith
    · rw [weightedHouse_neg]
      linarith [hk i]

end Main

theorem implicit_approximation_by_iteration : smallCoordinateSolutionStatement := by
  intro F _ _ r m s i₁ i₂ ℓ β A N hNonzero hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.hVanishDeg i₁).2
    omega
  have hVanish : ∀ i, congrBelowDegree 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.hVanishDeg i).1 μ hμ
    rw [coeff_map, this]
    simp
  have hSpanSq : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => mem_span_X_sq_of_order_two (hVanish i)
  have hNormLower : ∀ φ : F →+* ℂ, Real.exp A ≤ ‖φ ((N.a i₂ : 𝓞 F) : F)‖ :=
    fun φ => (N.placeBounds (InfinitePlace.mk φ)).1
  have hα0 : ((N.a i₂ : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have := hNormLower (Classical.arbitrary _)
    rw [h0, map_zero, norm_zero] at this
    exact (Real.exp_pos A).not_ge this
  have hHouseInv : house ((N.a i₂ : 𝓞 F) : F)⁻¹ ≤ Real.exp (-A) := by
    unfold house
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, map_inv₀, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos A) (hNormLower φ)
  have hA7 : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmrNonneg : (0 : ℝ) ≤ m * r := by positivity
  have hSumLe : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have hANonneg : 0 ≤ A := by nlinarith
  have hExpLe : Real.exp (-9) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 9])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  have hRhoNonneg12 : 0 ≤ ρ := by rw [hρ]; positivity
  have hRhoLe15 : ρ ≤ 1 := by
    have : Real.exp (ℓ - A) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hPowLeExp : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have hProdLe : (m : ℝ) ^ r * Real.exp β * ρ ≤ 1 / 2 := by
    calc (m : ℝ) ^ r * Real.exp β * ρ ≤ Real.exp (r * m) * Real.exp β * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowLeExp (Real.exp_pos β).le) hRhoNonneg12
      _ = 2 * Real.exp (r * m + β + (ℓ - A)) := by rw [hρ, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-9) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have hzBound : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, weightedHouseSum ℓ (z i) ≤ ρ) →
      ∀ i, weightedHouseSum ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i))) ≤ ρ / 2 := by
    intro z hz i
    have hB : ∀ μ, house ((map (algebraMap (𝓞 F) F) (N.h i)).coeff μ) ≤ Real.exp β :=
      fun μ => by rw [coeff_map]; exact N.h_le i μ
    have hDegSum2 : ∀ μ ∈ (map (algebraMap (𝓞 F) F) (N.h i)).support, 2 ≤ μ.degree :=
      fun μ hμ => by
        by_contra hlt
        exact mem_support_iff.mp hμ (by simpa using hVanish i μ (by omega))
    have hcard : ((map (algebraMap (𝓞 F) F) (N.h i)).support.card : ℝ) ≤ (m : ℝ) ^ r :=
      (Nat.cast_le.2 (Finset.card_le_card (support_map_subset _ _))).trans
        (card_support_le_of_total_degree_lt (N.hVanishDeg i).2)
    calc weightedHouseSum ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i)))
        ≤ (map (algebraMap (𝓞 F) F) (N.h i)).support.card * (Real.exp β * ρ ^ 2) :=
          weightedHouse_aeval_le_quadratic ℓ hB hRhoNonneg12 hRhoLe15 hz hDegSum2
      _ ≤ (m : ℝ) ^ r * (Real.exp β * ρ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) ^ r * Real.exp β * ρ) * ρ := by ring
      _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right hProdLe hRhoNonneg12
      _ = ρ / 2 := by ring
  have hMapEq : ∀ q : MvPolynomial (Fin r) (𝓞 F),
      map (algebraMap (𝓞 F) F)
        (aeval (fun j => (X j - C (N.a j) * X i₁ : MvPolynomial (Fin r) (𝓞 F))) q) =
        aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X, map_X, map_sub, map_C]
  have hG : ∀ i, N.jets i = X i - C ((N.a i : 𝓞 F) : F) * X i₁ +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
    intro i
    rw [BoundedTaylorRelations.jets, shearedCoordinate2, hMapEq, map_add, map_X, map_add, aeval_X]
  refine ⟨implicitIterate i₁ i₂ ((N.a i₂ : 𝓞 F) : F) (fun i => map (algebraMap (𝓞 F) F) (N.h i))
    (m + 1), fun i => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hρ]
    exact weightedHouse_implicitIterate_le ℓ hHouseInv hANonneg hρ hzBound (m + 1) i
  · exact constantCoeff_eq_zero_of_mem_span_X (implicitIterate_mem_span_X hSpanSq (m + 1) i)
  · exact shift_sub_iterate_mem_sup_pow (a := fun i => ((N.a i : 𝓞 F) : F)) hNonzero hα0 hA7 hSpanSq hG m i
  · exact implicitIterate_linear_identity hNonzero hα0 m
  · exact implicitIterate_residual_mem_pow hSpanSq m hi

theorem bounded_implicit_approximation : smallCoordinateSolutionStatement := implicit_approximation_by_iteration

end ArithmeticCore.NumberFields
