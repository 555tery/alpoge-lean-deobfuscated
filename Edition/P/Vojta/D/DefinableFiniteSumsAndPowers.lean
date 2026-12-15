/- Reading edition
Bounds degrees of finite sums and products of function field elements and derives
definability of finite folds, sums, products, natural and integer powers, and grid
polynomial evaluations.
-/

import P.Vojta.D.DefinableFunctionFieldArithmetic
noncomputable section
namespace ArithmeticCore.Vojta
namespace DefinableFrameTools
open MvPolynomial ValuedFunctionFields
open scoped Classical

theorem functionDegree_sum_le (hNatDegEq : degreeAxiomsHold) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, functionDegree ℂ (f i) ≤ c) : functionDegree ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (hNatDegEq ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((hNatDegEq ℂ K).add _ _).trans (by linarith [h j])

theorem functionDegree_prod_le (hNatDegEq : degreeAxiomsHold) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, functionDegree ℂ (f i) ≤ c) : functionDegree ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (hNatDegEq ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((hNatDegEq ℂ K).mul _ _).trans (by linarith [h j])

theorem finset_fold_unique {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hK : DefinableFieldElements)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
include hD hT hK

omit hT in
theorem definableFunction_finset_fold (hC : UniformlyFilteredDefinable Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hIndexJ : IsAdmissible8 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : uniformlyDefinableFunctions Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (hab2 : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) a b, definableFunctionFamily Γ' (ρ.pullback5 C) a → definableFunctionFamily Γ' (ρ.pullback5 C) b →
      definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ), definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (tensor_map_ringHom : ShiftChainCondition e) (hb : ∀ π x s, functionDegree ℂ (S π x s) ≤ e π) :
    definableFunctionFamily Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC tensor_map_ringHom (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine UniformlyDefinable.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (tensor_map_ringHom.comp ρ.components2) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [finset_fold_unique (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : UniformlyDefinable Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (uniformlyDefinableFunctions.pullback4 hf (Hom.identity4 Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : UniformlyDefinable Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.forallIndex (IsAdmissible8.abelianProd (IsAdmissible8.finset (hIndexJ.comp (ρ'.trans ρ).components2)) (hIndexJ.comp (ρ'.trans ρ).components2)) fun model4 hSwapFixThree sj =>
        UniformlyDefinable.congr (hD.imp (hD.pure (Γ := model4) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (hSwapFixThree.trans (ρ'.trans ρ))) (uniformlyDefinableFunctions.pullback4 hf hSwapFixThree fun π => insert (sj π).2 (sj π).1)
            (hab2 model4 (hSwapFixThree.trans (ρ'.trans ρ)) _ _ (uniformlyDefinableFunctions.pullback4 hf hSwapFixThree fun π => (sj π).1)
              (uniformlyDefinableFunctions.pullback4 hφ (hSwapFixThree.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have GateVarIndex : UniformlyDefinable Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (uniformlyDefinableFunctions.pullback4 hf (Hom.identity4 Γ'') fun _ => Finset.univ)
    exact UniformlyDefinable.congr (hD.and A (hD.and B GateVarIndex)) fun _ _ => Iff.rfl
  · rw [h2, finset_fold_unique (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem definableFunction_sum (hNatDegEq : degreeAxiomsHold) (hC : UniformlyFilteredDefinable Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hIndexJ : IsAdmissible8 J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : uniformlyDefinableFunctions Γ C J φ) : definableFunctionFamily Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, hScaledBound, hc⟩ := hφ.1
  obtain ⟨c', hcPrimePos, hc'⟩ := hScaledBound.exists_uniform_sigma_size_bound
  exact definableFunction_finset_fold hD hK hC hIndexJ hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => definableFunctionFamily.congr (definableFunction_zero hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (hIndexJ.2.mul hcPrimePos) fun π x s =>
      (functionDegree_sum_le hNatDegEq s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem definableFunction_prod (hNatDegEq : degreeAxiomsHold) (hC : UniformlyFilteredDefinable Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hIndexJ : IsAdmissible8 J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : uniformlyDefinableFunctions Γ C J φ) : definableFunctionFamily Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, hScaledBound, hc⟩ := hφ.1
  obtain ⟨c', hcPrimePos, hc'⟩ := hScaledBound.exists_uniform_sigma_size_bound
  exact definableFunction_finset_fold hD hK hC hIndexJ hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => definableFunctionFamily.congr (definable_one4 hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (hIndexJ.2.mul hcPrimePos) fun π x s =>
      (functionDegree_prod_le hNatDegEq s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem definableFunction_pow (hNatDegEq : degreeAxiomsHold) (hC : UniformlyFilteredDefinable Γ C) {φ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) {n : Γ.P → ℕ}
    (ofFunction : ShiftChainCondition n) : definableFunctionFamily Γ C fun π x => φ π x ^ n π :=
  definableFunctionFamily.congr (definableFunction_prod hD hT hK hNatDegEq hC (IsAdmissible8.fin ofFunction) (φ := fun π x _ => φ π x) (uniformlyDefinableFunctions.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem definableFunction_zpow (hNatDegEq : degreeAxiomsHold) (hC : UniformlyFilteredDefinable Γ C) {φ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) {n : Γ.P → ℤ}
    (ofFunction : ShiftChainCondition n) : definableFunctionFamily Γ C fun π x => φ π x ^ n π :=
  definableFunctionFamily.congr (hK.mul hC (definableFunction_pow hD hT hK hNatDegEq hC hφ (ofFunction.nat_abs.of_le2 fun π => by omega))
    (hK.inv hC (definableFunction_pow hD hT hK hNatDegEq hC hφ (ofFunction.nat_abs.of_le2 fun π => by omega)))) fun _ _ => zpow_eq_toNat_mul_inv _ _

theorem definableFunction_aeval_gridPoly (hNatDegEq : degreeAxiomsHold) (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (initialExponent : ShiftChainCondition D) (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) (hy : IsDefinableFamily Γ (fun _ => ℕ × ℕ) y) :
    definableFunctionFamily Γ C fun π x => aeval ![φ π x, ψ π x] (coordinateForm (D π) (y π x)) := by
  have hIndexJ : IsAdmissible8 fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (IsAdmissible8.fin (initialExponent.add (ShiftChainCondition.const 1))).abelianProd (IsAdmissible8.fin (initialExponent.add (ShiftChainCondition.const 1)))
  refine definableFunctionFamily.congr (definableFunction_sum hD hT hK hNatDegEq hC hIndexJ (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (uniformlyDefinableFunctions.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : ShiftChainCondition fun π => ((j π).1 : ℕ) := (initialExponent.comp ρ.components2).of_le2 fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : ShiftChainCondition fun π => ((j π).2 : ℕ) := (initialExponent.comp ρ.components2).of_le2 fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (IsDefinableFamily.pullback4 hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (definableFunction_pow hD hT hK hNatDegEq (hC.pull ρ) (hφ.pull ρ) t1))
        (definableFunction_pow hD hT hK hNatDegEq (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [coordinateForm, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end DefinableFrameTools
end ArithmeticCore.Vojta
