/- Reading edition
Constructs a quotient basis from unique bounded remainders and combines coefficient weight
estimates with leading coefficient elimination to derive weighted ideal power elimination.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciplesPart2

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

private def boundedExponent (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

private lemma bounded_exponent_apply (i : (v : φ) → Fin (a v)) (v : φ) : boundedExponent a i v = i v := by
  simp [boundedExponent]

private lemma bounded_exponent_injective : Function.Injective (boundedExponent a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← bounded_exponent_apply a i v, ← bounded_exponent_apply a j v, h]

private lemma coeff_bounded_monomial_sum [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B)
    (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (boundedExponent a i) (c i)).coeff (boundedExponent a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (bounded_exponent_injective a).eq_iff]
  simp

private lemma coeff_bounded_sum_outside [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (boundedExponent a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [bounded_exponent_apply]; exact (i v).isLt) hm

private lemma sum_bounded_monomials_eq2 [DecidableEq φ] {R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (boundedExponent a i) (R.coeff (boundedExponent a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = boundedExponent a fun v => ⟨m v, hm v⟩ := by ext v; rw [bounded_exponent_apply]
    rw [this, coeff_bounded_monomial_sum]
  · rw [coeff_bounded_sum_outside a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

private def UniqueBoundedRemainder : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

private lemma quotient_linear_combination_eq [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (boundedExponent a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (boundedExponent a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq, C_mul_monomial,
      mul_one]

private def quotientMonomialEquiv [DecidableEq φ] (hG : UniqueBoundedRemainder a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (boundedExponent a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [quotient_linear_combination_eq, Ideal.Quotient.eq_zero_iff_mem] at hc
      have hSupportLt : ∀ β ∈ (∑ i, monomial (boundedExponent a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (coeff_bounded_sum_outside a c h)
      have hP : ∑ i, monomial (boundedExponent a i) (c i) = 0 :=
        (hG _).unique ⟨hSupportLt, by rw [sub_self]; exact zero_mem _⟩
            ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← coeff_bounded_monomial_sum a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, hFBound⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (boundedExponent a i), by
        rw [quotient_linear_combination_eq, sum_bounded_monomials_eq2 a hR]; exact (Ideal.Quotient.eq.mpr hFBound).symm⟩

private lemma quotient_monomial_equiv_apply [DecidableEq φ] (hG : UniqueBoundedRemainder a G)
    (c : ((v : φ) → Fin (a v)) → B) :
    quotientMonomialEquiv a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (boundedExponent a i) (c i)) :=
  quotient_linear_combination_eq a G c

private def quotientMonomialBasis [DecidableEq φ] (hG : UniqueBoundedRemainder a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (quotientMonomialEquiv a G hG).symm

private lemma quotient_monomial_basis_apply [DecidableEq φ] (hG : UniqueBoundedRemainder a G)
    (i : (v : φ) → Fin (a v)) :
    quotientMonomialBasis a G hG i = Ideal.Quotient.mk _ (monomial (boundedExponent a i) (1 : B)) := by
  simp only [quotientMonomialBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [quotient_monomial_equiv_apply]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
      Pi.single_eq_same]

private lemma quotient_repr_eq_remainder_coeff [DecidableEq φ] (hG : UniqueBoundedRemainder a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (hFBound : F - R ∈ Ideal.span (Set.range G))
    (i : (v : φ) → Fin (a v)) :
    (quotientMonomialBasis a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i =
        R.coeff (boundedExponent a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      quotientMonomialEquiv a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (boundedExponent a i)) := by
    rw [quotient_monomial_equiv_apply, sum_bounded_monomials_eq2 a hR]
    exact Ideal.Quotient.eq.mpr hFBound
  rw [quotientMonomialBasis, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

private def CoeffWeightBound (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

private lemma CoeffWeightBound.zero4 (c y : ℕ) :
    CoeffWeightBound w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

private lemma CoeffWeightBound.one2 : CoeffWeightBound w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

private lemma CoeffWeightBound.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : CoeffWeightBound w c y P)
    (hQ : CoeffWeightBound w c y Q) : CoeffWeightBound w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

private lemma CoeffWeightBound.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : CoeffWeightBound w c₁ y₁ P) (hQ : CoeffWeightBound w c₂ y₂ Q) :
        CoeffWeightBound w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

private lemma CoeffWeightBound.units_smul2 {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : CoeffWeightBound w c y P) : CoeffWeightBound w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

private lemma CoeffWeightBound.sum2 {ι : Type} (s : Finset ι) {c y : ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, CoeffWeightBound w c y (P j)) : CoeffWeightBound w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffWeightBound.zero4 w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma CoeffWeightBound.prod3 {ι : Type} (s : Finset ι) {c y : ι → ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, CoeffWeightBound w (c j) (y j) (P j)) :
    CoeffWeightBound w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffWeightBound.one2 w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

private lemma coeff_linear_parameter_term (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (parameterTimesShear τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [parameterTimesShear, coeff_C_mul, coeff_map, mul_comm]

private lemma linear_term_coeff_support_subset {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((parameterTimesShear τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [coeff_linear_parameter_term, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

theorem determinantIdealPowerBound : RemaindersToWeightedElimination := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hJ
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, hMSpec, hMSpan⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + parameterTimesShear τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((parameterTimesShear τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.weightBound3 Q hQ) β m (linear_term_coeff_support_subset hm)
  have hGBox : HasWeightedPurePowerLeads (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have hNonzero : (parameterTimesShear τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((parameterTimesShear τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact hNonzero (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have hGWeight : ∀ v, HasCombinedWeightBound w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : UniqueBoundedRemainder a G := hU φ _ (w ∘ f) a g G hGBox
  let g₀ := parameterTimesShear τ f₀
  have hMonomialWeight : ∀ i : (v : φ) → Fin (a v), HasCombinedWeightBound w (w ∘ f) (g₀ * monomial (boundedExponent a i) 1)
      (γ + weight (w ∘ f) (boundedExponent a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - boundedExponent a i) + weight (w ∘ f)
          (boundedExponent a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R basisEntry hMemR2 hRemainderWeight using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (boundedExponent a i) 1) hGBox hGWeight (hMonomialWeight i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K))
      (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (quotientMonomialBasis a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (boundedExponent a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, quotient_monomial_basis_apply, ← map_mul,
        quotient_repr_eq_remainder_coeff a G hG (basisEntry i) (hMemR2 i)]
  have hNPermSum : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (boundedExponent a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (quotientMonomialBasis a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, hSpanDecomp⟩ := Ideal.mem_span_insert.mp hMSpan
  have hPowBound8 : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (quotientMonomialBasis a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, hSpanDecomp, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have hLeadingCoeffPowEq : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, hPowBound8, Polynomial.leadingCoeff_mul]
  have hNonzero : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have hNLeadingCoeffNeZero : N.leadingCoeff ≠ 0 := fun h0 => hNonzero (by rw [hLeadingCoeffPowEq, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ hNonzero (Subalgebra.pow_mem _ hMSpec _) (Dvd.intro_left _ hLeadingCoeffPowEq.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact
                                         J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have hImageMemI : ∀ Q ∈ U, parameterTimesShear τ Q ∈ I := fun Q hQ β hβ => by
    rw [coeff_linear_parameter_term]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (hJ Q hQ β hβ))
  have hGMemI : ∀ v, G v ∈ I := fun v β hβ => by
    have hNonzero : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [hNonzero, ite_false, zero_add]
    exact hImageMemI _ (hh v) β hβ
  have hSpanLeI : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hGMemI v)
  have hCoeffMemJPrime : ∀ i' i, weight (w ∘ f) (boundedExponent a i') ≤ δ → (R i).coeff (boundedExponent a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (boundedExponent a i) 1 ∈ I := I.mul_mem_right _ (hImageMemI f₀ hf₀)
    have h₂ := I.sub_mem h₁ (hSpanLeI (hMemR2 i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (boundedExponent a i) ≤ δ
  have hNMemJPrimePow : N ∈ J' ^ L.card := by
    rw [hNPermSum]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i =>
        weight (w ∘ f) (boundedExponent a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (boundedExponent a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi => hCoeffMemJPrime _ _ (Finset.mem_filter.mp hi).2
  have hLeadingCoeffMemJPow : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact hNMemJPrimePow
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (bounded_exponent_injective a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (boundedExponent a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [bounded_exponent_apply]
        rwa [this]
      · ext v; rw [bounded_exponent_apply]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have hWeightSumBound : CoeffWeightBound w (∑ i, weight (w ∘ f) (boundedExponent a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (boundedExponent a i)) N := by
    rw [hNPermSum]
    refine CoeffWeightBound.sum2 _ fun π _ => CoeffWeightBound.units_smul2 _ ?_
    have := CoeffWeightBound.prod3 Finset.univ (c := fun i => weight (w ∘ f) (boundedExponent a (π i)))
      (y := fun i => γ + weight (w ∘ f) (boundedExponent a i)) fun i _ => fun j m hm => hRemainderWeight i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (boundedExponent a i)), Finset.sum_add_distrib,
        Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, hNLeadingCoeffNeZero, hRS, by rw [hρ]; exact hLeadingCoeffMemJPow, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (hWeightSumBound N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end ArithmeticCore.PolynomialElimination
