/- Reading edition
Extends an asymptotic restriction to multivariate polynomials using weighted monomials and
controlled addition, and recovers the corresponding restriction on each coefficient.
-/

module
public import P.Consequences.A.AsymptoticRestrictionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def monomialWeight (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem monomialWeight_add (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    monomialWeight wt (β + β') = monomialWeight wt β + monomialWeight wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem monomialWeight_zero (wt : J → M → ℤ) : monomialWeight wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive RestrictedPolynomial (S : LeveledWeightedFiltration R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + monomialWeight wt β) ρ l → RestrictedPolynomial S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      RestrictedPolynomial S wt α ρ l a → RestrictedPolynomial S wt α ρ l b → RestrictedPolynomial S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → RestrictedPolynomial S wt α ρ l a → RestrictedPolynomial S wt α ρ' l' a

variable {S : LeveledWeightedFiltration R M L} {wt : J → M → ℤ}

private theorem restricted_zero (α : M → ℤ) (ρ : ℝ) (l : ℕ) : RestrictedPolynomial S wt α ρ l 0 := by
  simpa using RestrictedPolynomial.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem restricted_neg {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : RestrictedPolynomial S wt α ρ l a) : RestrictedPolynomial S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact RestrictedPolynomial.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact RestrictedPolynomial.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact RestrictedPolynomial.mono _ ρ ρ' l l' _ hρ hl ih

private theorem restricted_mul_monomial {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : RestrictedPolynomial S wt α ρ l a) (hc : c ∈ S.V (β + monomialWeight wt γ) ρ' l') :
    RestrictedPolynomial S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine RestrictedPolynomial.term _ _ _ _ _ ?_
    have hw : α + β + monomialWeight wt (δ + γ) = (α + monomialWeight wt δ) + (β + monomialWeight wt γ) := by
      rw [monomialWeight_add]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact RestrictedPolynomial.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact RestrictedPolynomial.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem restricted_mul {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : RestrictedPolynomial S wt α ρ l a) (hb : RestrictedPolynomial S wt β ρ' l' b) :
    RestrictedPolynomial S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact restricted_mul_monomial ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact RestrictedPolynomial.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact RestrictedPolynomial.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem coeff_mem_of_restricted {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : RestrictedPolynomial S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + monomialWeight wt β) ρ l := by
  classical
  induction h with
  | term ρ l γ c hc =>
    rw [coeff_monomial]
    split_ifs with hγ
    · subst hγ; exact hc
    · exact S.zero_mem _ _ _
  | add ρ l a b _ _ iha ihb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact S.add_mem _ _ _ _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact S.mono _ _ _ _ _ hρ hl ih

private theorem restricted_C {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    RestrictedPolynomial S wt α ρ l (C c) := by
  rw [C_apply]
  exact RestrictedPolynomial.term α ρ l 0 c (by rwa [monomialWeight_zero, add_zero])

private def polynomialRestriction (S : LeveledWeightedFiltration R M L) (wt : J → M →
    ℤ) : LeveledWeightedFiltration (MvPolynomial J R) M L where
  V α ρ l := {a | RestrictedPolynomial S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := RestrictedPolynomial.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := restricted_zero α ρ l
  one_mem := by
    rw [← C_1]
    exact restricted_C S.one_mem
  neg_mem _ _ _ _ ha := restricted_neg ha
  add_mem α ρ l a b ha hb := RestrictedPolynomial.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := restricted_mul ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact restricted_C (S.inv_mem j hj)

private theorem mem_polynomialRestriction_iff {S : LeveledWeightedFiltration R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (polynomialRestriction S wt).V α ρ l ↔ RestrictedPolynomial S wt α ρ l a :=
  Iff.rfl

theorem exists_weighted_polynomial_restriction : PolynomialExtensionOfClosure := by
  intro hSumSpec3 R M _ _ L S n J wt
  refine ⟨polynomialRestriction S wt, fun α ρ l a ha => restricted_C ha, fun j => ?_, ?_,
    fun α ρ l H hH β => coeff_mem_of_restricted hH β⟩
  · refine RestrictedPolynomial.term _ _ _ _ _ ?_
    have hw : -wt j + monomialWeight wt (Finsupp.single j 1) = 0 := by
      simp [monomialWeight, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (hSumSpec3 (MvPolynomial J R) M L (polynomialRestriction S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => mem_polynomialRestriction_iff.2 (RestrictedPolynomial.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end ArithmeticResults.Curves2
