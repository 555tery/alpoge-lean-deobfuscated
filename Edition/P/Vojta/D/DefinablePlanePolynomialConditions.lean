/- Reading edition
Establishes definability of bounded bivariate polynomial evaluation, nonconstancy, total
degree bounds and the conjunction of irreducibility with a degree bound.
-/

import P.Vojta.B.BivariateWindowPolynomials
noncomputable section
namespace ArithmeticCore.Vojta.PlaneCurve
open MvPolynomial
open scoped Classical

theorem shift_chain_condition_square_range_card {P : Type} [HasSize P] {D : P → ℕ} (hD : ShiftChainCondition D) :
    ShiftChainCondition fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (ShiftChainCondition.const 1)).mul (hD.add (ShiftChainCondition.const 1))

theorem few_optimal_coefficient_box {P : Type} [HasSize P] {D : P → ℕ} (hD : ShiftChainCondition D) :
    IsAdmissible8 fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (ShiftChainCondition.const 1)).mul (hD.add (ShiftChainCondition.const 1))

theorem definable_polynomial_eval (hT : DefinableComplexFunctions) {Γ : GaussianRayAgreement} {D : Γ.P → ℕ} {y a} (hD : ShiftChainCondition D)
    (hy : IsDefinableFamily Γ (fun _ => ℕ × ℕ) y) (ha : IsDefinableFamily Γ (fun _ => Fin 2) a) :
    IsDefinableValue Γ fun π x => eval (a π x) (coordinateForm (D π) (y π x)) := by
  refine IsDefinableValue.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (shift_chain_condition_square_range_card hD) ?_)
    (fun π x => eval_box_poly _ _ _)
  intro Γ' ρ j hj
  have hj1 : ShiftChainCondition fun π => (j π).1 := (hD.comp ρ.components2).of_le2 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : ShiftChainCondition fun π => (j π).2 := (hD.comp ρ.components2).of_le2 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.pullback4 ρ j) (hT.pow (ha.pullback4 ρ fun _ => 0) hj1)) (hT.pow (ha.pullback4 ρ fun _ => 1) hj2)

theorem definable_coefficient_extension (hL : DefinableLogic) (hT : DefinableComplexFunctions) {Γ : GaussianRayAgreement} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : IsDefinableFamily Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    IsDefinableFamily Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply IsDefinableFamily.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.pullback4 ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem definable_zero_pair (hT : DefinableComplexFunctions) {Γ : GaussianRayAgreement} : IsDefinableFamily Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  IsDefinableFamily.intro fun _ _ _ => hT.zero

theorem definable_exists_eval_ne_zero_eval (hL : DefinableLogic) (hT : DefinableComplexFunctions) {Γ : GaussianRayAgreement} {D : Γ.P → ℕ} {y} (hD : ShiftChainCondition D)
    (hy : IsDefinableFamily Γ (fun _ => ℕ × ℕ) y) :
    UniformlyDefinable Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (coordinateForm (D π) (y π x)) ≠ eval 0 (coordinateForm (D π) (y π x)) := by
  refine hL.forallFunction fun Γ' ρ a ha => ?_
  exact hT.ne (definable_polynomial_eval hT (hD.comp ρ.components2) (hy.pull ρ) ha) (definable_polynomial_eval hT (hD.comp ρ.components2) (hy.pull ρ) (definable_zero_pair hT))

theorem definable_total_degree_le (hL : DefinableLogic) (hT : DefinableComplexFunctions) {Γ : GaussianRayAgreement} {D : Γ.P → ℕ} {y} (hD : ShiftChainCondition D)
    (hy : IsDefinableFamily Γ (fun _ => ℕ × ℕ) y) : UniformlyDefinable Γ fun π x => (coordinateForm (D π) (y π x)).totalDegree ≤ D π := by
  refine UniformlyDefinable.congr (hL.forallIndex (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (few_optimal_coefficient_box hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.pullback4 ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [windowPoly_totalDegree_le_iff, Prod.forall]

theorem definable_irreducible_degree_le (hL : DefinableLogic) (hT : DefinableComplexFunctions) {Γ : GaussianRayAgreement} {D : Γ.P → ℕ} {y} (hD : ShiftChainCondition D)
    (hy : IsDefinableFamily Γ (fun _ => ℕ × ℕ) y) :
    UniformlyDefinable Γ fun π x => Irreducible (coordinateForm (D π) (y π x)) ∧ (coordinateForm (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : UniformlyDefinable Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (coordinateForm (D π) (ext (D π) u)) ≠ eval 0 (coordinateForm (D π) (ext (D π) u))) ∧
      (∃ t, eval t (coordinateForm (D π) (ext (D π) v)) ≠ eval 0 (coordinateForm (D π) (ext (D π) v))) ∧
      ∀ t, eval t (coordinateForm (D π) (y π x)) = eval t (coordinateForm (D π) (ext (D π) u)) * eval t (coordinateForm (D π) (ext (D π) v)) := by
    refine hL.forallFunction fun Γ' ρ u hu => ?_
    refine hL.forallFunction fun Γ'' ρ' v hWitness => ?_
    have hD' := (hD.comp ρ.components2).comp ρ'.components2
    have hu' := definable_coefficient_extension hL hT (hu.pull ρ')
    have hv' := definable_coefficient_extension hL hT hWitness
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (definable_exists_eval_ne_zero_eval hL hT hD' hu') (hL.and (definable_exists_eval_ne_zero_eval hL hT hD' hv') ?_)
    refine hL.existsFunction fun nextStage rhoNext t ht => ?_
    have hSpecAux := hD'.comp rhoNext.components2
    exact hT.eq (definable_polynomial_eval hT hSpecAux (hy'.pull rhoNext) ht)
      (hT.mul (definable_polynomial_eval hT hSpecAux (hu'.pull rhoNext) ht) (definable_polynomial_eval hT hSpecAux (hv'.pull rhoNext) ht))
  refine UniformlyDefinable.congr (hL.and (definable_total_degree_le hL hT hD hy) (hL.and (definable_exists_eval_ne_zero_eval hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (irreducible_iff_no_bounded_eval_factorization hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(irreducible_iff_no_bounded_eval_factorization hd).2 hi, hd⟩

end ArithmeticCore.Vojta.PlaneCurve
