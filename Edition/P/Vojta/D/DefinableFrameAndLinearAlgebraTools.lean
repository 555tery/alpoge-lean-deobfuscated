/- Reading edition
Proves fibre reindexing preserves definability, frames have nonconstant coordinate, and
definable families of function field elements have definable linear combinations,
independence, span membership, derivatives and existence of bounded frames.
-/

import P.Vojta.D.DefinableFiniteSumsAndPowers
noncomputable section
namespace ArithmeticCore.Vojta
namespace DefinableFrameTools
open MvPolynomial ValuedFunctionFields
open scoped Classical

def fibreMap (Γ : GaussianRayAgreement) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.parameterExtension W) (Γ.parameterExtension W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, ShiftChainCondition.of_sz_le ShiftChainCondition.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem fibre_definable_comp {Γ : GaussianRayAgreement} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : IsDefinableFamily Γ W' a)
    (f : ∀ π, W π → W' π) : IsDefinableFamily Γ W fun π x w => a π x (f π w) := IsDefinableValue.pull h (fibreMap Γ f)

def frameOfNonconstant2 (hCMul : FunctionFieldInputs) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (hCMul.valMul2 ℂ K f h).choose, (hCMul.valMul2 ℂ K f h).choose_spec⟩

theorem frame_x_nonconstant {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hK : DefinableFieldElements) (hNatDegEq : degreeAxiomsHold)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
include hD hT hK hNatDegEq

theorem definable_linear_combination (hC : UniformlyFilteredDefinable Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hIndexJ : IsAdmissible8 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : uniformlyDefinableFunctions Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : IsDefinableFamily Γ J a) :
    definableFunctionFamily Γ C fun π x => ∑ j, a π x j • φ π x j :=
  definableFunction_sum hD hT hK hNatDegEq hC hIndexJ (φ := fun π x j => a π x j • φ π x j)
    (uniformlyDefinableFunctions.intro fun _ ρ j => definableFunction_smul hT hK (hC.pull ρ) (IsDefinableFamily.pullback4 ha ρ j) (uniformlyDefinableFunctions.pullback4 hφ ρ j))

theorem definable_linearIndependent2 (hC : UniformlyFilteredDefinable Γ C) {J : Γ.P → Type} (hIndexJ : IsAdmissible8 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : uniformlyDefinableFunctions Γ C J φ) : UniformlyDefinable Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := hIndexJ.1 π; Fintype.ofFinite _
  refine UniformlyDefinable.congr (hD.existsFunction (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (definable_linear_combination hD hT hK hNatDegEq (hC.pull ρ) (hIndexJ.comp ρ.components2) (uniformlyDefinableFunctions.pull hφ ρ) ha)
      (definableFunction_zero hT hK (hC.pull ρ))) (hD.forallIndex (hIndexJ.comp ρ.components2) fun _ ρ' j =>
        UniformlyDefinable.congr (hT.eq (IsDefinableFamily.pullback4 ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem definable_mem_span (hC : UniformlyFilteredDefinable Γ C) {J : Γ.P → Type} (hIndexJ : IsAdmissible8 J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : uniformlyDefinableFunctions Γ C J φ) (hψ : definableFunctionFamily Γ C ψ) : UniformlyDefinable Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := hIndexJ.1 π; Fintype.ofFinite _
  refine UniformlyDefinable.congr (hD.forallFunction (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (definable_linear_combination hD hT hK hNatDegEq (hC.pull ρ) (hIndexJ.comp ρ.components2) (uniformlyDefinableFunctions.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem definable_partial_coeff_shift (Γ : GaussianRayAgreement) {D : Γ.P → ℕ} (initialExponent : ShiftChainCondition D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : IsDefinableFamily Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : IsDefinableFamily Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have isTerm_nat_binary : ShiftChainCondition fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (initialExponent.comp (ShiftChainCondition.sigma2 ShiftChainCondition.id')).of_le2 fun p => by split_ifs <;> omega
  refine IsDefinableValue.congr (hT.ite (hD.pure (Γ := Γ.parameterExtension fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat isTerm_nat_binary) (fibre_definable_comp ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit hNatDegEq in
include hNatDegEq in
theorem definable_derivative (hRefinement : frameDifferentialAxiomsHold) (hPD : planeModelDegreeBounds) (hHeightEstimates : CommonZeroAndDerivativeCriterion) (hC : UniformlyFilteredDefinable Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : definableFunctionFamily Γ C fun π x => (X π x).x) (hφ : definableFunctionFamily Γ C φ) :
    definableFunctionFamily Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := exists_bounded_genus hPD hC
  obtain ⟨hDecomp7, hSpanChain, hSpan2⟩ := hX.1
  obtain ⟨ev, hEvalChain, hRealization⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * hDecomp7 π)
    ((((ShiftChainCondition.const 2).mul hEvalChain).add ((ShiftChainCondition.const 2).mul tg)).add ((ShiftChainCondition.const 2).mul hSpanChain))
    (fun π x => ((hRefinement ℂ _).exists_dualising_nodal_derivation2 _ _).trans (by
      have := hg π x; have : functionDegree ℂ (X π x).x ≤ hDecomp7 π := hSpan2 π x; have := hRealization π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have initialExponent : ShiftChainCondition fun π => hDecomp7 (ρ.par π) + ev (ρ.par π) + 1 := ((hSpanChain.add hEvalChain).add (ShiftChainCondition.const 1)).comp ρ.components2
  refine UniformlyDefinable.congr (hD.existsFunction (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (coordinateForm (hDecomp7 (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (coordinateForm (hDecomp7 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < hDecomp7 (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (coordinateForm (hDecomp7 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < hDecomp7 (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (hHeightEstimates _ _ _ _ (by have : functionDegree ℂ (X (ρ.par π) (ρ.pt x)).x ≤ hDecomp7 (ρ.par π) := hSpan2 _ _; omega)
      (by have := hRealization (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have hCTwoLe := hC.pull (ρ'.trans ρ)
  have hCompChain := initialExponent.comp ρ'.components2
  have P0 := definableFunction_aeval_gridPoly hD hT hK hNatDegEq hCTwoLe hCompChain (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have hMulBound6 := definableFunction_aeval_gridPoly hD hT hK hNatDegEq hCTwoLe hCompChain (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (definable_partial_coeff_shift hD hT hK hNatDegEq Γ'' hCompChain ha 0)
  have BinaryPolynomial2 := definableFunction_aeval_gridPoly hD hT hK hNatDegEq hCTwoLe hCompChain (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (definable_partial_coeff_shift hD hT hK hNatDegEq Γ'' hCompChain ha 1)
  exact UniformlyDefinable.congr (hD.imp (hK.eq hCTwoLe P0 (definableFunction_zero hT hK hCTwoLe))
    (hK.eq hCTwoLe (hK.add hCTwoLe hMulBound6 (hK.mul hCTwoLe BinaryPolynomial2 (hψ.pull ρ'))) (definableFunction_zero hT hK hCTwoLe))) fun _ _ => by simp <;> exact Iff.rfl

omit hT hNatDegEq in
theorem exists_frame_definable (hCMul : FunctionFieldInputs) (hRefinement : frameDifferentialAxiomsHold) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : UniformlyFilteredDefinable Γ C) (tensor_map_ringHom : ShiftChainCondition e) (hb : ∀ π x X, R π x X → ∃ X', functionDegree ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.pullback5 C π x).K), (definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => (X π x).x) →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : UniformlyDefinable Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, frameOfNonconstant2 hCMul X.x h = X := fun π x X _ => (hRefinement ℂ _).ext _ _ rfl
  refine UniformlyDefinable.congr (definable_exists_bounded_degree hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (frameOfNonconstant2 hCMul f h)) e hC tensor_map_ringHom
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, frame_x_nonconstant X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (frameOfNonconstant2 hCMul (f π x) h))
      (hD.existsScalar fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => frameOfNonconstant2 hCMul (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, frame_x_nonconstant X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end DefinableFrameTools
end ArithmeticCore.Vojta
