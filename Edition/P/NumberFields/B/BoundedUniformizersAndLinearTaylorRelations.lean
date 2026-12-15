/- Reading edition
Constructs a bounded element of valuation one at every prime dividing δ and uses relation
gradients to lift linear Taylor differences under the stated surjectivity and divisibility
hypotheses.
-/

import P.NumberFields.T.TraceDualApproximationAndTaylorLifting
import P.NumberFields.P.PrincipalIdealRemainderBound

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

section RingSections
variable {R : Type} [CommRing R] {r : ℕ}

private lemma eq_zero_or_single_of_degree_lt_two {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma agree_two_of_constant_and_linear {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : congrBelowDegree 2 A B := by
  intro μ hμ
  rcases eq_zero_or_single_of_degree_lt_two hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma congrBelowDegree.coeff_zero_eq2 {A B : MvPolynomial (Fin r) R} (h : congrBelowDegree 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma congrBelowDegree.coeff_single_one_eq {A B : MvPolynomial (Fin r) R} (h : congrBelowDegree 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma coeff_single_one_X (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end RingSections

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma substTaylor_coeff_zero (P : MvPolynomial (Fin r) ℤ) :
    (taylorExpansion s P).coeff 0 = aeval s P := by
  change constantCoeff (taylorExpansion s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorExpansion]
  | add p q hp hq => simp only [taylorExpansion, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [taylorExpansion, map_mul, aeval_X] at *; rw [hp]; simp

private lemma pderiv_substTaylor (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (taylorExpansion s P) = taylorExpansion s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorExpansion]
  | add p q hp hq => simp only [taylorExpansion, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [taylorExpansion, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma substTaylor_coeff_single_one (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (taylorExpansion s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (taylorExpansion s P) 0
  rw [pderiv_substTaylor, substTaylor_coeff_zero] at h
  simpa using h.symm

private lemma aeval_surjective_of_value_surjective (hs : Function.Surjective (value2 s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [value2, squarefreeMonomialDerivative]

private def evalGradient2 (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma gradientAt_apply (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    evalGradient2 s P j = aeval s (pderiv j P) := rfl

private lemma gradientAt_add (P Q : MvPolynomial (Fin r) ℤ) : evalGradient2 s (P + Q) = evalGradient2 s P + evalGradient2 s Q := by
  ext j; simp [evalGradient2]

private lemma gradientAt_sub (P Q : MvPolynomial (Fin r) ℤ) : evalGradient2 s (P - Q) = evalGradient2 s P - evalGradient2 s Q := by
  ext j; simp [evalGradient2]

private lemma gradientAt_mul (P Q : MvPolynomial (Fin r) ℤ) :
    evalGradient2 s (P * Q) = aeval s P • evalGradient2 s Q + aeval s Q • evalGradient2 s P := by
  ext j; simp [evalGradient2, Derivation.leibniz]

private lemma gradientAt_pow (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    evalGradient2 s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • evalGradient2 s P := by
  ext j; simp [evalGradient2]; ring

private lemma gradientAt_X (i : Fin r) : evalGradient2 s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [evalGradient2, pderiv_X]
  · simp [evalGradient2, pderiv_X, h, Ne.symm h]

private lemma gradientAt_X_sub_C (i : Fin r) (v : ℤ) : evalGradient2 s (X i - C v) = Pi.single i 1 := by
  rw [gradientAt_sub, ← gradientAt_X s i]
  ext j; simp [evalGradient2]

private def relationGradientSpan : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ evalGradient2 s P = g}

private lemma exists_relation_of_mem_gradientSpan
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ relationGradientSpan s) : ∃ P, aeval s P = 0 ∧ evalGradient2 s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [evalGradient2]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], gradientAt_add s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [gradientAt_mul, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma eq_sum_smul_single_one2 {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma top_le_of_single_mem {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [eq_sum_smul_single_one2 x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma top_le_sup_mul_smul_top {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (hIndexJ : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl hIndexJ) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma maximal_le_span_sup_square {P : Ideal (𝓞 F)} [hMax10 : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (hMem85 : θ ∈ P) (hNotMemSq3 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP hMax10.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hDvdEq⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hDvdEq
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hMem85) (Ideal.pow_le_self two_ne_zero)
    rw [hDvdEq, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hMax10.ne_top hle
  · rw [hDvdEq, pow_one]
  · rw [hDvdEq] at hmem
    exact absurd hmem hNotMemSq3

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma gradient_span_with_single_mod_maximal
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [hMax10 : P.IsMaximal] (hP : P ≠ ⊥) (hMem85 : θ ∈ P)
    (hNotMemSq3 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ relationGradientSpan s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ relationGradientSpan s) ⊔ P • ⊤ with hK'
  have hSmulMem : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → evalGradient2 s Q' ∈ K' → evalGradient2 s Q ∈ K' := by
    intro Q Q' h h'
    have hd : evalGradient2 s Q - evalGradient2 s Q' ∈ K' := by
      rw [← gradientAt_sub]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → evalGradient2 s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → evalGradient2 s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [gradientAt_mul]
      exact K'.add_mem (hSmulMem _ ha _) (hSmulMem _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [gradientAt_add]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have hAevalEq : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → evalGradient2 s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (maximal_le_span_sup_square hP hMem85 hNotMemSq3 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, hAevalEq]) ?_
    rw [gradientAt_add, gradientAt_mul, gradientAt_X_sub_C, hAevalEq]
    refine K'.add_mem (K'.add_mem ?_ (hSmulMem _ hMem85 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hFrobMem : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hMem : ∀ Q, evalGradient2 s Q ∈ K' := by
    intro Q
    have hsplit : evalGradient2 s Q =
        evalGradient2 s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + evalGradient2 s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [gradientAt_sub, sub_add_cancel]
    rw [hsplit, gradientAt_pow]
    exact K'.add_mem (hP1 _ (hFrobMem (aeval s Q)) _ (by simp)) (hSmulMem _ (P.mul_mem_right _ hq) _)
  exact top_le_of_single_mem fun i => gradientAt_X s i ▸ hMem (X i)

private lemma gradient_span_with_single_eq_top
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (hDeltaNe9 : δ ≠ 0)
    (hUniformizer6 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ relationGradientSpan s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ relationGradientSpan s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ relationGradientSpan s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact hDeltaNe9 (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have hDeltaMem : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := hUniformizer6 p inferInstance hDeltaMem
      exact top_le_sup_mul_smul_top (gradient_span_with_single_mod_maximal s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have hSpanSmulLe : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [eq_sum_smul_single_one2 x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl hSpanSmulLe)

private lemma infinite_place_le_house16 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma house_le_of_forall_place_le (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma exists_bounded_local_uniformizer (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ idealApproximationConstant F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hSpanNe : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hSpanNe]
  have hNeBot : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hSpanNe (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (hNeBot P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (hNeBot P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := principal_ideal_approximation F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P hMax10 hPrimeDvd => ?_⟩
  · have hμ : 0 ≤ idealApproximationConstant F := by unfold idealApproximationConstant; positivity
    have h := house_le_of_forall_place_le ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (infinite_place_le_house16 w _) hμ)
    simpa [house_pow] using h
  · have hPMem : P ∈ S := (hmem P).2 ⟨hMax10.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hPrimeDvd⟩
    have h1 : y - x ⟨P, hPMem⟩ ∈ P ^ 2 := hy P hPMem
    have hMulMem : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hPrimeDvd 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, hPMem⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 hMulMem
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, hPMem⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, hPMem⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem linear_taylor_relations_of_gradients : distinguishedCoordinateStatement := by
  intro F _ _ δ hδ
  obtain ⟨θ, hThetaSpec, hθ⟩ := exists_bounded_local_uniformizer δ hδ
  refine ⟨θ, hThetaSpec, fun r s i₁ v hs hsurj hSurjAux i => ?_⟩
  have hSpanEq := aeval_surjective_of_value_surjective s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ relationGradientSpan s := by
    intro i
    obtain ⟨P, hP⟩ := hSurjAux i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.coeff_zero_eq2
      rw [substTaylor_coeff_zero] at h
      simpa using h
    · ext j
      have h := hP.coeff_single_one_eq j
      rw [substTaylor_coeff_single_one] at h
      rw [gradientAt_apply, h, coeff_C_mul, coeff_single_one_X]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ relationGradientSpan s :=
    gradient_span_with_single_eq_top s hSpanEq hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := exists_relation_of_mem_gradientSpan s hSpanEq hz
  refine ⟨a, P, agree_two_of_constant_and_linear ?_ fun j => ?_⟩
  · rw [substTaylor_coeff_zero, hP0]
    simp
  · rw [substTaylor_coeff_single_one, coeff_sub, coeff_C_mul, coeff_single_one_X, coeff_single_one_X,
      ← gradientAt_apply]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem bounded_linear_taylor_relations : distinguishedCoordinateStatement := linear_taylor_relations_of_gradients

end ArithmeticCore.NumberFields
