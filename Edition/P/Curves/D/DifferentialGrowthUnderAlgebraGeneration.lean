/- Reading edition
Shows that differentials expressible as subring multiples of a fixed scaled form retain
this property under products, eligible inverses, and algebra generation.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace fiber_differential_growth
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def Good (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem is_growth_function_mul {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : Good R κ ϑ g) (hh' : Good R κ ϑ h) : Good R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem is_growth_function_inv {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : Good R κ ϑ g) : Good R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem growth_of_mem_adjoin {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, Good R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : Good R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact is_growth_function_mul (hR hx') (hR hy') hx hy

end fiber_differential_growth

theorem fiber_differential_growth : WeightedReductionStep := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ hComparisonStep z
  have hη : pointImage φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have homogeneous_eq_span_variable_pow : pointImage φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have hCoefNe : Φ.c (pointImage φ.q) ≠ 0 := (hS Φ (pointImage φ.q)).1
  have hunit : IsUnitAt2 (pointImage φ.q) (Φ.c (φ.i z) / Φ.c (pointImage φ.q)) := (hS Φ (φ.i z)).2.2.1 _ homogeneous_eq_span_variable_pow
  obtain ⟨⟨v, hWitness, hNz2⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have mul_mem_V_add : ∀ a b α β, HasValueAt φ.q a α → HasValueAt φ.q b β → HasValueAt φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨hA7, rfl⟩ := (hWitness _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (hWitness _ _).1 hb
    exact (hWitness _ _).2 ⟨mul_mem hA7 hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have hKappaPos : κ ≠ 0 := (hNz2 _).2 hunit
  have hValPos8 : HasValueAt φ.q (Φ.c (φ.i z) / Φ.c (pointImage φ.q)) κ := (hWitness _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.WittWeightAtLeast (Φ.c (φ.i z)) F e → e ∈ SmoothCurveData.localRing2 (φ.i z) → ∀ f',
      HasValueAt φ.q F f' → ∃ e' ∈ SmoothCurveData.localRing2 z, (IsUnitAt2 z e' ↔ IsUnitAt2 (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e hsAux7 he f' hf'
    obtain ⟨e', hEPrimeBound, hEMem8, hEStep2, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', hEMem8, hEStep2, hComparisonStep.2 F (e * (Φ.c (φ.i z) / Φ.c (pointImage φ.q))) f' (e' * κ) ?_ hf'
      (mul_mem_V_add _ _ _ _ hEPrimeBound hValPos8)⟩
    unfold NodalFamily2.WittWeightAtLeast at hsAux7 ⊢
    rw [hsAux7]
    congr 1
    field_simp
  refine ⟨κ, hKappaPos, hValPos8, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, hChart2⟩ := Φ.exists_chart_containing (φ.i z)
    have hTail11 : pointImage φ.q ∈ χ.U := homogeneous_eq_span_variable_pow.mem_open χ.U.isOpen hChart2
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.toAffineChartData).1 hTail11
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.toAffineChartData).2 t ρ hres
    have hMemW : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact hTail11
    have hzMem3 : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := hChart2
    have hSections := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) hMemW
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ SmoothCurveData.localRing2 z := by
      intro g hg
      rw [hadj] at hg
      exact (hSections.2.1 g).1 hg z hzMem3
    have hgen : ∀ s ∈ Set.range ρ, fiber_differential_growth.Good (SmoothCurveData.localRing2 z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have hAevalY := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) hChart2).1
      obtain ⟨e, he, hsAux7⟩ := (hS Φ (φ.i z)).2.2.2 _ hAevalY
      obtain ⟨e', heBound2, -, hD⟩ := step _ e hsAux7 he (ρ a) (hres.2.2 a)
      exact ⟨e', heBound2, hD⟩
    obtain ⟨s, hsAux3, hs0, hInvMem2, hMemW6⟩ := (hSections.2.2 hW).1 z hzMem3 f hf
    rw [← hadj] at hsAux3 hMemW6
    have hgs := fiber_differential_growth.growth_of_mem_adjoin hsub hgen hsAux3
    have hConj7 := fiber_differential_growth.growth_of_mem_adjoin hsub hgen hMemW6
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact fiber_differential_growth.is_growth_function_mul (hsub hMemW6) hInvMem2 hConj7 (fiber_differential_growth.is_growth_function_inv hInvMem2 hgs)
  · obtain ⟨F, hF', e, hsAux7, hSpan2⟩ := (hN Φ E φ).1 z
    obtain ⟨f', hFBound11, hFMem8, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, hEStep2, hD⟩ := step F e hsAux7 hSpan2.2.1 f' hFBound11
    exact ⟨f', hFMem8, e', hEStep2.2 hSpan2, hD⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
