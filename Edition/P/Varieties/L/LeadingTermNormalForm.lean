/- Reading edition
Proves that every nonzero tensor over an algebraically closed field admits a
block-preserving change of basis whose weighted leading part is semistable, using
convexity and action axioms.
-/

import P.Varieties.F.FoundationalInputBundle
import P.Varieties.R.RationalWeightSizeTools
set_option autoImplicit false

namespace ProjectiveVarieties2.K
open Matrix

theorem SignedDigits2.mul32 {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : IsBlockDiagonal κ g) (hh : IsBlockDiagonal κ h) :
    IsBlockDiagonal κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem lead_normal_form_exists : TensorActionLaws → ConvexMinNormPoint → LeadingTermSemistable := by
  intro al hProd5 Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (SignedDigits2.eval2 I n).symm
  have hNonzero : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | act2 h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, act2 h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := SignedDigits2.exists_nat_balanced_combination (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, IsBlockDiagonal κ h ∧ h.det ≠ 0 ∧ S = {I | act2 h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (hNonzero h hd).to_subtype
      exact hProd5 ι _ fun s i => (wt (s : {I | act2 h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, localizationMap, rfl, to_heightLt_single⟩ := SignedDigits2.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : IsBlockDiagonal κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have hNLt : IsBlockDiagonal n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, hGrowth10⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (act2 h x)
  obtain ⟨a7, hNext2⟩ := (hGrowth10 (fun i i' hh => hNLt i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact hNLt i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, matrixCentralizer, cs⟩ := c2 _ ⟨l'.map ψ * h, SignedDigits2.mul32 lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero to_heightLt_single hd, rfl⟩
    (fun I hI => hNext2 I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => matrixCentralizer I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, hMulRightLe, -⟩ := al R ι m d n l' l' (a ∘ lead d n (act2 h x))
  have b1 := congrFun (hMulRightLe k j).1 I
  have b2 := congrFun (hMulRightLe Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (act2 h x) = φ ∘ lead d n (act2 h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (act2 h x) = lead d n (act2 h x) := funext fun J => localizationMap _
  rw [e1, hI] at b1
  have first_index_card_le_two_pow_T : act2 l' (a ∘ lead d n (act2 h x)) I = 0 := hj (by rw [map_zero]; exact b1)
  rw [e2, ← a7, ← a1, Function.comp_apply, first_index_card_le_two_pow_T, map_zero] at b2
  apply h1
  have first_construction_cost_le_size : lead d n (act2 (l'.map ψ * h) x) I = act2 (l'.map ψ * h) x I := if_pos h2
  rw [← first_construction_cost_le_size]; exact b2.symm

end ProjectiveVarieties2.K
