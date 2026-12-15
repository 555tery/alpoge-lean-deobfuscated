/- Reading edition
Shows that component germs dominated by a common valuation coincide and that a shared germ
determines the component valuation under the generic sequence hypothesis.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace component_germ_uniqueness

theorem reduction_eq_zero_iff_valuation_lt_one {M : ImportedModel} (Γ : RelativeHeightBounds M) (x : Γ.V) :
    Γ.ρ x = 0 ↔ Γ.V.valuation x.1 < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal Γ.ρ Γ.surjective_to_field]
  exact Γ.V.valuation_lt_one_iff x

theorem base_valuation_lt_one_iff_maximal {M : ImportedModel} (Γ : RelativeHeightBounds M) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal M.O := by
  have h := reduction_eq_zero_iff_valuation_lt_one Γ ⟨_, Γ.base a⟩
  rw [Γ.const a, map_eq_zero_iff _ (algebraMap M.residueField4 Γ.L).injective,
    IsLocalRing.residue_eq_zero_iff] at h
  exact h.symm

theorem valuation_one_of_shared_germ {M : ImportedModel} (hG : ModelValuationProperties) {Γ Γ' : RelativeHeightBounds M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A)
    (hA' : IsComponentGerm Γ' Q' A) {s : M.K} (hs : s ∈ A) (h1 : Γ.V.valuation s = 1) :
    Γ'.V.valuation s = 1 := by
  by_contra hNonzero
  have hlt : Γ'.V.valuation s < 1 :=
    lt_of_le_of_ne ((Γ'.V.valuation_le_one_iff s).2 (hA'.le hs)) hNonzero
  obtain ⟨a, ha⟩ := (hG M Γ').2.2.1 s
  have haMemV : algebraMap M.F M.K a ∈ Γ'.V := by
    rw [← Γ'.V.valuation_le_one_iff, ← ha]
    exact hlt.le
  obtain ⟨a0, rfl⟩ := ((hG M Γ').2.2.2.1 a).1 haMemV
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hNz2 : Γ'.V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ha0 : algebraMap M.O M.K a0 ≠ 0 := (Valuation.ne_zero_iff _).1 (ha ▸ hNz2)
  obtain ⟨g, hg⟩ : ∃ g, g = s * (algebraMap M.O M.K a0)⁻¹ := ⟨_, rfl⟩
  have hsg : a0 • g = s := by
    rw [Algebra.smul_def, hg, mul_comm s, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hg1 : Γ'.V.valuation g = 1 := by
    rw [hg, map_mul, map_inv₀, ← ha, mul_inv_cancel₀ hNz2]
  have hgV : g ∈ Γ'.V := (Γ'.V.valuation_le_one_iff g).1 hg1.le
  have hgA : g ∈ A := hA'.saturated g hgV a0 (by rintro rfl; exact ha0 (map_zero _))
    (by rw [hsg]; exact hs)
  have hgValLeOne : Γ.V.valuation g ≤ 1 := (Γ.V.valuation_le_one_iff g).2 (hA.le hgA)
  have hm : a0 ∈ IsLocalRing.maximalIdeal M.O := (base_valuation_lt_one_iff_maximal Γ' a0).1 (ha ▸ hlt)
  have hlt' := (base_valuation_lt_one_iff_maximal Γ a0).2 hm
  have hslt : Γ.V.valuation s < 1 := by
    rw [← hsg, Algebra.smul_def, map_mul]
    calc _ ≤ Γ.V.valuation (algebraMap M.O M.K a0) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  exact absurd h1 hslt.ne

theorem valuation_le_of_shared_germ {M : ImportedModel} (hG : ModelValuationProperties) {Γ Γ' : RelativeHeightBounds M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A)
    (hA' : IsComponentGerm Γ' Q' A) : Γ.V ≤ Γ'.V := by
  intro f hf
  obtain ⟨c, hc, hMemA, -⟩ := hA.chart2
  have hVAux4 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (hMemA hx)
  obtain ⟨s, hs, hs1, hMulEvalBound⟩ := ((hG M Γ).2.2.2.2 c hc hVAux4).1 f hf
  have hs' := valuation_one_of_shared_germ hG hA hA' (hMemA hs) hs1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    exact zero_ne_one hs'
  have hinv : s⁻¹ ∈ Γ'.V :=
    (Γ'.V.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hs', inv_one]))
  have hfe : f = s⁻¹ * (s * f) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hfe]
  exact mul_mem hinv (hA'.le (hMemA hMulEvalBound))

theorem valuation_eq_one_of_unit2 {K : Type} [Field K] (W : ValuationSubring K) {s : K} (hs : s ∈ W)
    (hsi : s⁻¹ ∈ W) (hs0 : s ≠ 0) : W.valuation s = 1 := by
  have h1 := (W.valuation_le_one_iff s).2 hs
  have h2 := (W.valuation_le_one_iff _).2 hsi
  have hm : W.valuation s * W.valuation s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.valuation s * W.valuation s⁻¹ := hm.symm
    _ ≤ W.valuation s * 1 := by gcongr
    _ = W.valuation s := mul_one _

theorem germ_le_of_common_dominator {M : ImportedModel} {Γ Γ' : RelativeHeightBounds M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A A' : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A)
    (hA' : IsComponentGerm Γ' Q' A') (W : ValuationSubring M.K) (hW : InvClosedOnUnits W (A : Set M.K))
    (hW' : InvClosedOnUnits W (A' : Set M.K)) : A ≤ A' := by
  intro x hx
  obtain ⟨c, hc, hMemA, hloc⟩ := hA.chart2
  obtain ⟨c', hc', hcAux4, -⟩ := hA'.chart2
  obtain ⟨s, hs, hs0, hsi, hsx⟩ := hloc x hx
  have hCoeff4 : (c.1 : Set M.K) ⊆ W := fun y hy => hW.1 (hMemA hy)
  have hSpace3 : (c'.1 : Set M.K) ⊆ W := fun y hy => hW'.1 (hcAux4 hy)
  obtain ⟨t, ht, htLower, htx⟩ := M.atlas.separated W c' hc' c hc hSpace3 hCoeff4 (s * x) hsx
  obtain ⟨u, hu, hu1, hus⟩ := M.atlas.separated W c' hc' c hc hSpace3 hCoeff4 s hs
  have hs1 : W.valuation s = 1 := valuation_eq_one_of_unit2 W (hW.1 (hMemA hs)) (hW.1 hsi) hs0
  have he1 : W.valuation (u * s * t) = 1 := by
    rw [map_mul, map_mul, hu1, hs1, htLower, one_mul, one_mul]
  have he0 : u * s * t ≠ 0 := by
    intro h
    rw [h, map_zero] at he1
    exact zero_ne_one he1
  have hExpLe8 : (u * s * t)⁻¹ ∈ A' := hW'.2 _ (hcAux4 (c'.1.mul_mem hus ht)) he1
  have hxe : x = (u * s * t)⁻¹ * (u * (t * (s * x))) := by
    rw [show u * (t * (s * x)) = u * s * t * x by ring, ← mul_assoc, inv_mul_cancel₀ he0,
      one_mul]
  rw [hxe]
  exact A'.mul_mem hExpLe8 (A'.mul_mem (hcAux4 hu) (hcAux4 htx))

end component_germ_uniqueness

theorem component_germ_uniqueness : GermUniquenessOfGenericRoots := by
  intro hG M Γ Γ' Q Q' A A' hA hA'
  refine ⟨fun W hW hW' => le_antisymm (component_germ_uniqueness.germ_le_of_common_dominator hA hA' W hW hW')
    (component_germ_uniqueness.germ_le_of_common_dominator hA' hA W hW' hW), ?_⟩
  rintro rfl
  exact le_antisymm (component_germ_uniqueness.valuation_le_of_shared_germ hG hA hA')
    (component_germ_uniqueness.valuation_le_of_shared_germ hG hA' hA)

end ArithmeticCore.SmoothCurveData
