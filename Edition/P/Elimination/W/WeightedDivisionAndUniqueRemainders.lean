/- Reading edition
Constructs a division basis for polynomials with monic pure power leading terms and proves
uniqueness of bounded remainders and preservation of combined weight bounds.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciplesPart2

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

section AuxiliaryResults3

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

private def HasMonicWeightLead (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

private lemma support_weight_mul_lt {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

private lemma support_weight_le_lead {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : HasMonicWeightLead u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

private lemma monomial_has_monic_weight_lead (t : φ →₀ ℕ) : HasMonicWeightLead u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

private lemma monic_weight_lead_mul {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : HasMonicWeightLead u P t)
    (hQ : HasMonicWeightLead u Q s) :
    HasMonicWeightLead u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by
    rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q *
      (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact support_weight_mul_lt u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact support_weight_mul_lt u (support_weight_le_lead u hQ) hP γ h

private lemma monic_weight_lead_pow {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : HasMonicWeightLead u P t) (k : ℕ) :
    HasMonicWeightLead u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact monic_weight_lead_mul u ih h

private lemma monic_weight_lead_prod_pow (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, HasMonicWeightLead u (G v) (t v)) : HasMonicWeightLead u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact monic_weight_lead_mul u (monic_weight_lead_pow u (h v) (e v)) ih

private lemma mem_of_support_monomials_mem {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end AuxiliaryResults3

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

private def divisionBasisElement (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

private def divisionLeadIndex (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

private abbrev DivisionBasisIndex (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

private lemma division_lead_index_apply (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    divisionLeadIndex a e β w = e w * a w + β w := by
  classical
  simp [divisionLeadIndex, Finsupp.single_apply]

private lemma division_lead_index_injective {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : divisionLeadIndex a e β = divisionLeadIndex a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [division_lead_index_apply] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have hEvalEq : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨hEvalEq, ?_⟩
    rw [hEvalEq] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

private lemma division_basis_has_monic_lead (hG : HasWeightedPurePowerLeads u a g G) (e β : φ →₀ ℕ) :
    HasMonicWeightLead u (divisionBasisElement G e β) (divisionLeadIndex a e β) := by
  refine monic_weight_lead_mul u (monic_weight_lead_prod_pow u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (monomial_has_monic_weight_lead u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

private lemma division_basis_add_single (e β : φ →₀ ℕ) (v : φ) :
    divisionBasisElement G (e + Finsupp.single v 1) β = divisionBasisElement G e β * G v := by
  classical
  have hWitness : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [divisionBasisElement, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, hWitness]
  ring

private lemma division_basis_mem_ideal {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    divisionBasisElement G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, hWitness⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) hWitness).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [divisionBasisElement, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma mem_span_division_basis (hG : HasWeightedPurePowerLeads u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : DivisionBasisIndex a => divisionBasisElement G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B
          (Set.range fun p : DivisionBasisIndex a => divisionBasisElement G p.1.1 p.1.2) from
    mem_of_support_monomials_mem fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ hGamma
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : divisionLeadIndex a e β = γ :=
    Finsupp.ext fun v => by simp [division_lead_index_apply, e, β, Nat.div_add_mod']
  have hmem : divisionBasisElement G e β ∈ Submodule.span B
      (Set.range fun p : DivisionBasisIndex a => divisionBasisElement G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have hLow4 : divisionBasisElement G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : DivisionBasisIndex a => divisionBasisElement G p.1.1 p.1.2) := by
    refine mem_of_support_monomials_mem fun δ hδ => ?_
    have hTopAux := division_basis_has_monic_lead u hG e β δ (by rwa [htop])
    rw [htop, hGamma] at hTopAux
    exact ih _ hTopAux δ rfl
  simpa using Submodule.sub_mem _ hmem hLow4

private lemma division_basis_linear_independent (hG : HasWeightedPurePowerLeads u a g G) :
    LinearIndependent B fun p : DivisionBasisIndex a => divisionBasisElement G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨i, his, hci⟩ := hNonzero
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : DivisionBasisIndex a => weight u (divisionLeadIndex a i.1.1 i.1.2))
        ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : DivisionBasisIndex a,
      weight u (divisionLeadIndex a i.1.1 i.1.2) ≤ weight u (divisionLeadIndex a j.1.1 j.1.2) →
      (divisionBasisElement G i.1.1 i.1.2).coeff (divisionLeadIndex a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have hLow4 : (divisionBasisElement G i.1.1 i.1.2 - monomial (divisionLeadIndex a i.1.1 i.1.2) 1).coeff
        (divisionLeadIndex a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (division_basis_has_monic_lead u hG _ _ _
          (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at hLow4
    rw [hLow4]
    by_cases hij : i = j
    · subst hij
      simp
    · have hNonzero : divisionLeadIndex a i.1.1 i.1.2 ≠ divisionLeadIndex a j.1.1 j.1.2 := fun heq => by
        have := division_lead_index_injective i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, hNonzero]
  have hc : (∑ i ∈ s, c i • divisionBasisElement G i.1.1 i.1.2).coeff (divisionLeadIndex a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (divisionLeadIndex a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci : c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h

end Box

theorem uniqueBoxRemainder : UniqueBoxRemainder := by
  intro φ B _ _ u a g G hG F
  classical
  let b : DivisionBasisIndex a → MvPolynomial φ B := fun p => divisionBasisElement G p.1.1 p.1.2
  let s₀ : Set (DivisionBasisIndex a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (division_basis_linear_independent u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := mem_span_division_basis u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have hProduct3 : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show divisionBasisElement G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [divisionBasisElement, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have hBoundedSupport : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) →
      R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => mem_of_support_monomials_mem fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, divisionBasisElement]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact division_basis_mem_ideal (G := G) hp p.1.2
  have hIdealMemSpan : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (mem_span_division_basis u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact division_basis_add_single _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => hProduct3 hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, hRRep2⟩
    have hSubMemIdeal : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := hIdealMemSpan _ (by
      have := I.sub_mem hSubMemIdeal hRRep2
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (hBoundedSupport R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma support_mul_coeff_decomposition {c d : Polynomial (MvPolynomial σ K)} {i : ℕ}
    {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma combined_weight_bound_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : HasCombinedWeightBound w u F y) (hF' : HasCombinedWeightBound w u F' y) : HasCombinedWeightBound w u (F + F') y := by
  classical
  intro β i m hm
  have hCoeffAdd : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [hCoeffAdd] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma combined_weight_bound_neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : HasCombinedWeightBound w u F y) : HasCombinedWeightBound w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma combined_weight_bound_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    HasCombinedWeightBound w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def HasWeightedRemainder (w : σ → ℕ) (u a : φ → ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ HasCombinedWeightBound w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma zero_has_weighted_remainder : HasWeightedRemainder w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma HasWeightedRemainder.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasWeightedRemainder w u a G y F) (hF' : HasWeightedRemainder w u a G y F') :
        HasWeightedRemainder w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hRRep2, hRProperty⟩ := hF
  obtain ⟨R', hR', hRemainder, hControl⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, combined_weight_bound_add hRProperty hControl⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem hRRep2 hRemainder

private lemma HasWeightedRemainder.neg2 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasWeightedRemainder w u a G y F) : HasWeightedRemainder w u a G y (-F) := by
  obtain ⟨R, hR, hRRep2, hRProperty⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, combined_weight_bound_neg hRProperty⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem hRRep2

private lemma HasWeightedRemainder.of_sub_mem_ideal {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : HasWeightedRemainder w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) :
        HasWeightedRemainder w u a G y F := by
  obtain ⟨R, hR, hRRep2, hRProperty⟩ := hF'
  refine ⟨R, hR, ?_, hRProperty⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hRRep2

private lemma sum_has_weighted_remainder {ι : Type} (s : Finset ι)
    (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, HasWeightedRemainder w u a G y (F i)) : HasWeightedRemainder w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => HasWeightedRemainder.add) zero_has_weighted_remainder hF

private lemma monomial_has_weighted_remainder {g : ℕ} (hG : HasWeightedPurePowerLeads u a g G)
    (hgGrowth : ∀ v, HasCombinedWeightBound w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) →
          HasWeightedRemainder w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c hBeta hc
  by_cases hProduct3 : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, combined_weight_bound_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hProduct3
  push Not at hProduct3
  obtain ⟨v, hWitness⟩ := hProduct3
  obtain ⟨hav, hLow4⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hWitness)).symm
  have hWeightEq : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support,
      monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : HasWeightedRemainder w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine sum_has_weighted_remainder _ _ fun γ hγ => ?_
    have hGammaWeight := hLow4 γ hγ
    have hNonzero : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at hGammaWeight
      exact lt_irrefl _ hGammaWeight
    have hCoeffEq : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, hNonzero]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← hBeta, map_add, hWeightEq]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := support_mul_coeff_decomposition hm
    have h₁ := hc j m₁ hm₁
    have h₂ := hgGrowth v γ k m₂ (hCoeffEq ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.neg2.of_sub_mem_ideal ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem weightedRemainderBound : WeightedBoxRemainder := by
  intro σ φ K _ _ w u a g y G F hG hgGrowth hF
  classical
  rw [as_sum F]
  exact sum_has_weighted_remainder _ _ fun β _ => monomial_has_weighted_remainder hG hgGrowth _ β _ rfl fun i m hm =>
      hF β i m hm

end ArithmeticCore.PolynomialElimination

end

end
