/- Reading edition
Shows some index choice makes the target product evaluate nonzero, using Frobenius
evaluation formulas, nonzero coefficient vectors of homogeneous forms and a nonsingular
matrix twisted by Frobenius powers.
-/

module
public import P.Arithmetic.W.WittDeterminantVanishingSteps

@[expose] public section

noncomputable section
namespace ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure

namespace NonvanishingProductSelection

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem ev_coeff_zero_wittVariables (hn : 0 < n) (x : CoordinateFamily p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((wittVariables p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [wittVariables, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem ev_frobeniusLift4 (hn : 0 < n) (x : CoordinateFamily p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (wittFrobeniusSubstitution p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (wittFrobeniusSubstitution p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, map_pow, aeval_X, ev_coeff_zero_wittVariables hn]
  exact DFunLike.congr_fun hc f

theorem ev_eval_witt_coeff_zero (hn : 0 < n) (x : CoordinateFamily p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : CoordPolynomial K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => wittVariables p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact ev_coeff_zero_wittVariables hn x (g l)

theorem coeff_vector_ne_zero_of_homogeneous_ne_zero {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra hNonzero
    exact hs (hh.coeff_eq_zero hNonzero)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem exists_sum_frobenius_pow_ne_zero [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set frobY := (iterateFrobenius K p m).mapMatrix Y
  have hDetAux4 : frobY.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  refine hDetAux4 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← imported_bound_spec b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [frobY, iterateFrobenius_def]

end NonvanishingProductSelection

open NonvanishingProductSelection in
theorem nonvanishing_product_selection_holds : NonvanishingProductSelection := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn hMon hsurj hh hx
  have hFrob : ∀ f, ev K _ x (wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := ev_frobeniusLift4 hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have hAction4 : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => exists_sum_frobenius_pow_ne_zero (n - 1) _ (hx' i).2.2.2 (coeff_vector_ne_zero_of_homogeneous_ne_zero hsurj (hh i).1 (hh i).2)
  choose b hb using hAction4
  refine ⟨b, ?_⟩
  simp only [vanishingTargetProduct, denominatorProductPower, auxVariableFrobenius, copyDenominatorFrobenius, formCoeffCombination, map_mul, map_prod, map_pow, map_sum, map_smul,
    hFrob, aeval_X, smul_eq_mul, ev_eval_witt_coeff_zero hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
