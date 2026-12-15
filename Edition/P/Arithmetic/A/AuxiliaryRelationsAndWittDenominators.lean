/- Reading edition
Constructs bounded homogeneous polynomials from monomial relations, proves specialization
commutes with ring maps, and establishes nonvanishing of Witt denominator Frobenius
powers.
-/

import P.Vojta.W.WittChartAndQuotientFoundations

section

noncomputable section
namespace ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs
  ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

def HomogeneousRelationOfMonomialSum : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, logHouse (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        hasSmallHomogeneousRelation κ L y

end ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates

end

end

section

noncomputable section
namespace ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs
  ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V (evalParamsVars)

def SpecializationEvaluationNaturality : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (evalParamsVars c x g)

def DenominatorFrobeniusPowerNonzero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    denominatorFrobeniusPower p K n (β := β) den ≠ 0

end ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates

end

end

section

noncomputable section
namespace ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates
open MvPolynomial NumberField Module ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V (evalParamsVars)

namespace LogHouseEstimates

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_zero : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, NumberField.house]

theorem logHouse_natCast (additionLawsExistIff : HouseBoundsStatement) (n : ℕ) : logHouse (n : 𝓞 F) = integerLogHeight n := by
  simpa using ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem logHouse_one2 (additionLawsExistIff : HouseBoundsStatement) : logHouse (1 : 𝓞 F) = 0 := by
  simpa [integerLogHeight] using logHouse_natCast (F := F) additionLawsExistIff 1

theorem logHouse_prod_le (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    logHouse (∏ i ∈ s, g i) ≤ ∑ i ∈ s, logHouse (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_one2 additionLawsExistIff]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((additionLawsExistIff F).2 (g a) (∏ i ∈ s, g i)).1]

theorem logHouse_pow_le (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  simpa using logHouse_prod_le additionLawsExistIff (Finset.range n) (fun _ => x)

theorem logHouse_monomial_le (additionLawsExistIff : HouseBoundsStatement) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, logHouse (y j) ≤ B) : logHouse (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (logHouse_prod_le additionLawsExistIff _ _).trans (Finset.sum_le_sum fun j _ =>
    (logHouse_pow_le additionLawsExistIff _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem logHouse_sum_le3 (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHouse (g i) ≤ B) : logHouse (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((additionLawsExistIff F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (logHouse (g a)) (logHouse (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem logHouse_det_le (additionLawsExistIff : HouseBoundsStatement) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, logHouse (A i j) ≤ B) :
    logHouse A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have hPointwise : ∀ π : Equiv.Perm μ, logHouse (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : logHouse (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (logHouse_prod_le additionLawsExistIff _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((additionLawsExistIff F).2 _ 0).2.2.1]
  refine (logHouse_sum_le3 additionLawsExistIff _ _ (by positivity) fun π _ => hPointwise π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end LogHouseEstimates

end ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates

end

end

section

noncomputable section
namespace ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates
open MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)

namespace HomogeneousRelationOfMonomialSum

theorem logHouse_zero {F : Type} [Field F] [NumberField F] : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, NumberField.house]

theorem coeff_sum_monomials_of_injective {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hMon : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hMon.ne hi]
  · simp

theorem coeff_sum_monomials_of_not_mem {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end HomogeneousRelationOfMonomialSum

open HomogeneousRelationOfMonomialSum in
theorem homogeneous_relation_of_monomial_sum : HomogeneousRelationOfMonomialSum := by
  intro σ μ _ κ mon hMon hMonAux F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_monomials_of_injective mon hMon c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hMonAux b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_monomials_of_injective mon hMon c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_monomials_of_not_mem mon c a ha, logHouse_zero]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates

end

end

section

noncomputable section
namespace ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates
open MvPolynomial ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open ArithmeticCore.V (evalParamsVars)

theorem specialization_evaluation_naturality : SpecializationEvaluationNaturality := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, evalParamsVars]
  | add p q hp hq => simp only [specialize, evalParamsVars, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, evalParamsVars, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates

end

end

section

noncomputable section
namespace ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

namespace DenominatorFrobeniusPowerNonzero

theorem coeff_zero_eval2 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem eval_witt_denominator_constant_coeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [evalWittPolynomial, coe_eval₂Hom, coeff_zero_eval2, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, coeff_zero_eval2]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [wittVariables, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end DenominatorFrobeniusPowerNonzero

open DenominatorFrobeniusPowerNonzero in
theorem denominator_frobenius_power_ne_zero : DenominatorFrobeniusPowerNonzero := by
  intro p _ K _ n α β den x hn hx hEq
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hEq
  rw [denominatorFrobeniusPower, map_pow, eval_witt_denominator_constant_coeff p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates

end

end
