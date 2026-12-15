import RationalAbc.Elimination.BoxRemainder
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Weighted bound for box remainders

Project 11, P.M37136. Original mathematics: Alpöge–Anonymous–Claude.

Reduce a monomial outside the exponent box using the corresponding
monic generator. The outer weight strictly decreases, whereas the
combined inner and outer weight remains bounded. Strong induction
and coefficient-support bounds yield a remainder satisfying the
original weight budget, with no restriction on the intermediate
univariate degree. The original proof is retained with readable
names and the shared BoxGenerators predicate.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 10–12
def NestedWeightBound {σ φ K : Type} [Field K] (w : σ → ℕ) (u : φ → ℕ)
    (G : MvPolynomial φ (Polynomial (MvPolynomial σ K))) (y : ℕ) : Prop :=
  ∀ β i, ∀ a ∈ ((G.coeff β).coeff i).support, weight w a + weight u β ≤ y

-- Project 11 · P.M90124 · lines 36–40
def WeightedRemainderBound : Prop :=
  ∀ (σ φ K : Type) [Fintype φ] [Field K] (w : σ → ℕ) (u a : φ → ℕ) (g y : ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))),
    BoxGenerators u a g G → (∀ v, NestedWeightBound w u (G v) g) → NestedWeightBound w u F y →
    ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ NestedWeightBound w u R y

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

-- Project 11 · P.M37136 · lines 9–16
private lemma support_coefficient_mul {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

-- Project 11 · P.M37136 · lines 18–25
private lemma nestedWeight_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : NestedWeightBound w u F y) (hF' : NestedWeightBound w u F' y) : NestedWeightBound w u (F + F') y := by
  classical
  intro β i m hm
  have hCoeff : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [hCoeff] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

-- Project 11 · P.M37136 · lines 27–31
private lemma nestedWeight_neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : NestedWeightBound w u F y) : NestedWeightBound w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

-- Project 11 · P.M37136 · lines 33–41
private lemma nestedWeight_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    NestedWeightBound w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

-- Project 11 · P.M37136 · lines 43–45
private def HasBoundedRemainder (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ NestedWeightBound w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

-- Project 11 · P.M37136 · lines 49–50
private lemma boundedRemainder_zero : HasBoundedRemainder w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

-- Project 11 · P.M37136 · lines 52–61
private lemma HasBoundedRemainder.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasBoundedRemainder w u a G y F) (hF' : HasBoundedRemainder w u a G y F') : HasBoundedRemainder w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hIdeal, hWeightR⟩ := hF
  obtain ⟨R', hR', hIdeal', hWeightR'⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, nestedWeight_add hWeightR hWeightR'⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · convert (Ideal.add_mem _ hIdeal hIdeal') using 1 <;> ring

-- Project 11 · P.M37136 · lines 63–68
private lemma HasBoundedRemainder.neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasBoundedRemainder w u a G y F) : HasBoundedRemainder w u a G y (-F) := by
  obtain ⟨R, hR, hIdeal, hWeightR⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, nestedWeight_neg hWeightR⟩
  rw [neg_sub_neg, ← neg_sub]
  convert (Ideal.mul_mem_left _ (-1) hIdeal) using 1 <;> ring

-- Project 11 · P.M37136 · lines 70–75
private lemma HasBoundedRemainder.of_sub_mem_ideal {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : HasBoundedRemainder w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : HasBoundedRemainder w u a G y F := by
  obtain ⟨R, hR, hIdeal, hWeightR⟩ := hF'
  refine ⟨R, hR, ?_, hWeightR⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hIdeal

-- Project 11 · P.M37136 · lines 77–79
private lemma boundedRemainder_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, HasBoundedRemainder w u a G y (F i)) : HasBoundedRemainder w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => HasBoundedRemainder.add) boundedRemainder_zero hF

-- Project 11 · P.M37136 · lines 81–123
private lemma boundedRemainder_monomial {g : ℕ} (hG : BoxGenerators u a g G) (hGeneratorWeight : ∀ v, NestedWeightBound w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → HasBoundedRemainder w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c hDegree hc
  by_cases hBox : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, nestedWeight_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hBox
  push Not at hBox
  obtain ⟨v, hExponent⟩ := hBox
  obtain ⟨hav, hLower⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hExponent)).symm
  have hDegreeSplit : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    have hsum_eq : (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) = monomial β' c * H := by
      simp_rw [← monomial_mul_monomial]
      rw [← Finset.mul_sum, ← H.as_sum]
    rw [hsum_eq, show H = G v - X v ^ a v from rfl]
    calc
      monomial β c = monomial β' c * X v ^ a v := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hβ]
      _ = _ := by ring
  have hsum : HasBoundedRemainder w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine boundedRemainder_sum _ _ fun γ hγ => ?_
    have hTermWeight := hLower γ hγ
    have hDistinct : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at hTermWeight
      exact lt_irrefl _ hTermWeight
    have hCoefficient : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, hDistinct]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← hDegree, map_add, hDegreeSplit]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := support_coefficient_mul hm
    have h₁ := hc j m₁ hm₁
    have h₂ := hGeneratorWeight v γ k m₂ (hCoefficient ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.neg.of_sub_mem_ideal ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

-- Project 11 · P.M37136 · lines 125–129
theorem weighted_remainder_bound : WeightedRemainderBound := by
  intro σ φ K _ _ w u a g y G F hG hGeneratorWeight hF
  classical
  rw [as_sum F]
  exact boundedRemainder_sum _ _ fun β _ => boundedRemainder_monomial hG hGeneratorWeight _ β _ rfl fun i m hm => hF β i m hm

end RationalAbcReading.Elimination
