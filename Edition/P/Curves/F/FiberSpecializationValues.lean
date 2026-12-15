/- Reading edition
Develops the value relation for rational functions at points, including multiplicativity,
powers, uniqueness and inverses, and rescales differential sections along curves to prove
the fiber specialization step.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential NodalFamily2

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem mem_localRing_of_hasValueAt {f : X.functionField} {a : L} (h : HasValueAt p f a) :
    f ∈ localRing2 (pointImage p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem hasValueAt_mul {f g : X.functionField} {a b : L} (hf : HasValueAt p f a)
    (hg : HasValueAt p g b) :
    HasValueAt p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem hasValueAt_pow {f : X.functionField} {a : L} (hf : HasValueAt p f a) (m : ℕ) :
    HasValueAt p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem hasValueAt_unique4 (hGramIntegral : PointEvaluationProperties) {f : X.functionField} {a b : L}
    (ha : HasValueAt p f a) (hb : HasValueAt p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := hGramIntegral X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem hasValueAt_inv (hGramIntegral : PointEvaluationProperties) {f : X.functionField} {a : L} (ha : HasValueAt p f a)
    (ha0 : a ≠ 0) :
    HasValueAt p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, hImageUnit⟩, -⟩ := hGramIntegral X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (hImageUnit ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem power_smul5 {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    power2 k m (a • ω) = a ^ m • power2 k m ω := by
  unfold power2
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem hasValueAt_rescaled_restriction (hGramIntegral : PointEvaluationProperties) (uniformBoundedModel : RestrictionProperty) (SL : NodalLocalWeightProperties)
    {Φ : NodalFamily2} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (hKappaPos : κ ≠ 0) (hκ : HasValueAt φ.q (Φ.c (φ.i y) / Φ.c (pointImage φ.q)) κ)
    (hη : HasValueAt φ.q (η / Φ.c (pointImage φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ localRing2 (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ localRing2 y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      pointImage p = y → (HasValueAt (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ HasValueAt p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := uniformBoundedModel φ.C.X Φ.X φ.i
  obtain ⟨f', hfMem8, hfReg, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (pointImage φ.q)).1
  have hg : HasValueAt φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := hasValueAt_mul _ hη
      (hasValueAt_pow _ (hasValueAt_inv _ hGramIntegral hκ hKappaPos) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := hasValueAt_unique4 _ hGramIntegral hfMem8 hg
  exact ⟨hfReg, hiff⟩

end


theorem fiber_specialization_step : FiberSpecializationStep := by
  intro G _ hGramIntegral uniformBoundedModel placeCoefficientIndex ValuationLowerBound2 SL firstStageValue LieFrameReduction Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.parameter_and_mass_invariance E φ.C 0).1 x
  obtain ⟨-, hTau1, hPAux2⟩ := ValuationLowerBound2 E φ.C x τ hτ
  obtain ⟨ϑ, hComparisonStep⟩ := firstStageValue Φ E φ
  obtain ⟨weight12, hwNe, hwReg, hreg, hAtZero3, hfNeZero2, e0, he0, heLocal⟩ := LieFrameReduction Φ E φ ϑ hComparisonStep x.centre2
  obtain ⟨e2, heTwo3, hDTau2⟩ := hreg τ hTau1
  obtain ⟨e1, heOne2, heOneLocal⟩ := hPAux2 hAtZero3 hfNeZero2
  have he : e0 = e1 * e2 := by
    have h := heLocal.symm.trans heOneLocal
    rw [hDTau2, smul_smul] at h
    have h' := smul_left_injective φ.C.field hComparisonStep.1 h
    exact mul_right_cancel₀ hwNe (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have hESq : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have hInvLocal : e2⁻¹ ∈ localRing2 x.centre2 := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem heOne2 he0.2.2
  obtain ⟨⟨ψ, hMemV3, hPsiMem⟩, -⟩ := hGramIntegral φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, hInvLocal⟩ = l := ⟨_, rfl⟩
  have hlBound5 : HasValueAt x.1 e2⁻¹ l := (hMemV3 _ _).2 ⟨hInvLocal, hl⟩
  have hLowerBound : l ≠ 0 :=
    hl ▸ (hPsiMem ⟨e2⁻¹, hInvLocal⟩).2 ⟨inv_ne_zero hESq, hInvLocal, by rw [inv_inv]; exact heTwo3⟩
  have hw0 : e2 * weight12 ≠ 0 := mul_ne_zero hESq hwNe
  refine ⟨τ, (e2 * weight12)⁻¹, l, hτ, hLowerBound, ?_, ?_⟩
  · rw [hDTau2, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact hComparisonStep
  intro T m η η' α hT hHalf hα hα0
  have huSpec : pointImage (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.centre2 := rfl
  rw [huSpec] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ hLowerBound)⟩
  · simp only [pluriforms2, Submodule.mem_iInf]
    intro y hy
    obtain ⟨scale14, hWeightNe, hWeightReg, -, hFixE, hfy, hScale8, hLoc5, hDomD⟩ := LieFrameReduction Φ E φ ϑ hComparisonStep y
    have hR := (hasValueAt_rescaled_restriction hGramIntegral uniformBoundedModel SL φ m η η' y scale14 hWeightNe hWeightReg hHalf
      (hT y hy)).1
    have hThetaEq11 : ϑ = (hScale8 * scale14)⁻¹ • KaehlerDifferential.D E φ.C.field hFixE := by
      rw [hDomD, smul_smul, inv_mul_cancel₀ (mul_ne_zero hLoc5.1 hWeightNe), one_smul]
    have hs : (η' * (e2 * weight12)⁻¹ ^ m) • power2 E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * scale14⁻¹ ^ m * hScale8⁻¹ ^ m) • power2 E m (KaehlerDifferential.D E φ.C.field hFixE) := by
      rw [mul_smul, ← power_smul5, hDTau2, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, hThetaEq11, power_smul5, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem hLoc5.2.2 m), fun _ => hFixE, fun _ => hfy, rfl⟩
  · have hR := hasValueAt_rescaled_restriction hGramIntegral uniformBoundedModel SL φ m η η' x.centre2 weight12 hwNe hwReg hHalf
      (by have h := mem_localRing_of_hasValueAt _ hα; rwa [huSpec] at h)
    have hWitness := (hR.2 E x.1 α rfl).1 hα
    have hVSpec3 := hasValueAt_mul _ hWitness (hasValueAt_pow _ hlBound5 m)
    refine ((placeCoefficientIndex E φ.C).2.2 x _ _).1 ?_
    convert hVSpec3 using 1
    ring

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
