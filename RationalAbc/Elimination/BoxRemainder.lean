import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring

/-!
# Unique box remainder for weighted monic generators

Project 11, P.M31342. Original mathematics: Alpöge–Anonymous–Claude.

Each generator has a pure power as its leading monomial and all other
terms have strictly smaller weight. Divide the exponents by the
corresponding powers to index a triangular basis by quotient and
remainder. The basis elements with nonzero quotient span the ideal;
the complementary elements have exponents in the box. This gives
existence and uniqueness over any commutative coefficient ring.
The original proof is retained with descriptive names.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 28–29
def BoxGenerators {φ B : Type} [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B) : Prop :=
  0 < g ∧ ∀ v, a v * u v = g ∧ ∀ β ∈ (G v - X v ^ a v).support, weight u β < g

-- Project 11 · P.M90124 · lines 31–34
def UniqueBoxRemainder : Prop :=
  ∀ (φ B : Type) [Fintype φ] [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B), BoxGenerators u a g G →
    ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
      (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

section LeadingTerms

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

-- Project 11 · P.M31342 · lines 11–12
private def HasLeadingMonomial (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

-- Project 11 · P.M31342 · lines 14–21
private lemma product_weight_lt {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

-- Project 11 · P.M31342 · lines 23–30
private lemma weight_le_leading {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : HasLeadingMonomial u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

-- Project 11 · P.M31342 · lines 32–34
private lemma monomial_has_leading (t : φ →₀ ℕ) : HasLeadingMonomial u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

-- Project 11 · P.M31342 · lines 36–49
private lemma leading_mul {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : HasLeadingMonomial u P t) (hQ : HasLeadingMonomial u Q s) :
    HasLeadingMonomial u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q * (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact product_weight_lt u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact product_weight_lt u (weight_le_leading u hQ) hP γ h

-- Project 11 · P.M31342 · lines 51–55
private lemma leading_pow {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : HasLeadingMonomial u P t) (k : ℕ) :
    HasLeadingMonomial u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact leading_mul u ih h

-- Project 11 · P.M31342 · lines 57–64
private lemma leading_prod (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, HasLeadingMonomial u (G v) (t v)) : HasLeadingMonomial u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s hNotMem ih =>
    rw [Finset.prod_insert hNotMem, Finset.sum_insert hNotMem]
    exact leading_mul u (leading_pow u (h v) (e v)) ih

-- Project 11 · P.M31342 · lines 66–73
private lemma mem_of_monomials {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end LeadingTerms

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

-- Project 11 · P.M31342 · lines 81–82
private def boxPolynomial (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

-- Project 11 · P.M31342 · lines 84–85
private def boxIndex (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

-- Project 11 · P.M31342 · lines 87–87
private abbrev BoxPair (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

-- Project 11 · P.M31342 · lines 89–92
private lemma boxIndex_apply (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    boxIndex a e β w = e w * a w + β w := by
  classical
  simp [boxIndex, Finsupp.single_apply]

-- Project 11 · P.M31342 · lines 94–114
private lemma boxIndex_injective {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : boxIndex a e β = boxIndex a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [boxIndex_apply] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have heq : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨heq, ?_⟩
    rw [heq] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

-- Project 11 · P.M31342 · lines 118–125
private lemma boxPolynomial_leading (hG : BoxGenerators u a g G) (e β : φ →₀ ℕ) :
    HasLeadingMonomial u (boxPolynomial G e β) (boxIndex a e β) := by
  refine leading_mul u (leading_prod u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (monomial_has_leading u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

-- Project 11 · P.M31342 · lines 127–134
private lemma boxPolynomial_succ (e β : φ →₀ ℕ) (v : φ) :
    boxPolynomial G (e + Finsupp.single v 1) β = boxPolynomial G e β * G v := by
  classical
  have h : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [boxPolynomial, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, h]
  ring

-- Project 11 · P.M31342 · lines 136–142
private lemma boxPolynomial_mem_ideal {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    boxPolynomial G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, h⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) h).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [boxPolynomial, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

-- Project 11 · P.M31342 · lines 144–170
private lemma boxPolynomial_spans (hG : BoxGenerators u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : BoxPair a => boxPolynomial G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B (Set.range fun p : BoxPair a => boxPolynomial G p.1.1 p.1.2) from
    mem_of_monomials fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ hWeight
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : boxIndex a e β = γ :=
    Finsupp.ext fun v => by simp [boxIndex_apply, e, β, Nat.div_add_mod']
  have hmem : boxPolynomial G e β ∈ Submodule.span B (Set.range fun p : BoxPair a => boxPolynomial G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have hDiff : boxPolynomial G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : BoxPair a => boxPolynomial G p.1.1 p.1.2) := by
    refine mem_of_monomials fun δ hδ => ?_
    have hLower := boxPolynomial_leading u hG e β δ (by rwa [htop])
    rw [htop, hWeight] at hLower
    exact ih _ hLower δ rfl
  simpa using Submodule.sub_mem _ hmem hDiff

-- Project 11 · P.M31342 · lines 172–212
private lemma boxPolynomial_independent (hG : BoxGenerators u a g G) :
    LinearIndependent B fun p : BoxPair a => boxPolynomial G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra hContra
  push Not at hContra
  obtain ⟨i, his, hci⟩ := hContra
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : BoxPair a => weight u (boxIndex a i.1.1 i.1.2)) ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : BoxPair a,
      weight u (boxIndex a i.1.1 i.1.2) ≤ weight u (boxIndex a j.1.1 j.1.2) →
      (boxPolynomial G i.1.1 i.1.2).coeff (boxIndex a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have hDiff : (boxPolynomial G i.1.1 i.1.2 - monomial (boxIndex a i.1.1 i.1.2) 1).coeff
        (boxIndex a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (boxPolynomial_leading u hG _ _ _ (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at hDiff
    rw [hDiff]
    by_cases hij : i = j
    · subst hij
      simp
    · have hContra : boxIndex a i.1.1 i.1.2 ≠ boxIndex a j.1.1 j.1.2 := fun heq => by
        have := boxIndex_injective i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, hContra]
  have hc : (∑ i ∈ s, c i • boxPolynomial G i.1.1 i.1.2).coeff (boxIndex a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (boxIndex a j.1.1 j.1.2) := by rw [hs]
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

-- Project 11 · P.M31342 · lines 216–275
theorem unique_box_remainder : UniqueBoxRemainder := by
  intro φ B _ _ u a g G hG F
  classical
  let b : BoxPair a → MvPolynomial φ B := fun p => boxPolynomial G p.1.1 p.1.2
  let s₀ : Set (BoxPair a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (boxPolynomial_independent u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := boxPolynomial_spans u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have hBox : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show boxPolynomial G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [boxPolynomial, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have hBoxSpan : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) → R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => mem_of_monomials fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, boxPolynomial]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact boxPolynomial_mem_ideal (G := G) hp p.1.2
  have hIdealSpan : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (boxPolynomial_spans u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact boxPolynomial_succ _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => hBox hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, hRideal⟩
    have hzideal : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := hIdealSpan _ (by
      have := I.sub_mem hzideal hRideal
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (hBoxSpan R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end RationalAbcReading.Elimination
