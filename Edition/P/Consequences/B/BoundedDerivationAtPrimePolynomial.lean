/- Reading edition
Constructs a derivation bounded by one on a polynomial localization and uniformly bounded
on a finite module extension, with derivative of the evaluated prime having valuation one.
-/

module
public import P.Vojta.A.AssembledLogJacobianBounds

@[expose] public section

noncomputable section

namespace ArithmeticResults.GeneratedCotangent2

open MvPolynomial

theorem exists_bounded_deriv_at_prime {K : Type} [Field K] [CharZero K]
    (κ : IntermediateField ℚ K) {s : ℕ} (T : Fin s → K) (hT : IsTranscendenceBasis κ T)
    (q : MvPolynomial (Fin s) κ) (hq : Prime q) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (hRLeB2 : R ≤ B) (hBe : ∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K))
    (hBMem : ∀ b ∈ B, v b ≤ 1) :
    ∃ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) ∧ (∃ N, ∀ b ∈ B, v (d b) ≤ N) ∧
      v (d (aeval T q)) = 1 := by
  classical
  obtain ⟨D, hAuxiliary2, hDT⟩ := ArithmeticCore.V.LogJacobianBounds.dual_derivations_exist K κ (Fin s) T hT
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have hNonDivNe : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have hAevalMem : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R := fun p =>
    (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have hInvMem : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R := fun b hb =>
    (hR _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (hNonDivNe b hb)]⟩
  have hValLeOne : ∀ r ∈ R, v r ≤ 1 := fun r hr => hBMem r (hRLeB2 hr)
  have hDerivPderiv : ∀ i (p : MvPolynomial (Fin s) κ), D i (aeval T p) = aeval T (pderiv i p) := by
    intro i p
    induction p using MvPolynomial.induction_on
    next a =>
      rw [aeval_C, pderiv_C, map_zero]
      exact hAuxiliary2 i _ a.2
    next p p' hp hp' =>
      rw [map_add, map_add, map_add, map_add, hp, hp']
    next p j hp =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hDT, pderiv_X]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  obtain ⟨i, hi⟩ := ArithmeticCore.V.LogJacobianBounds.exists_pderiv_not_dvd_by_prime hq
  have hdR : ∀ r ∈ R, D i r ∈ R := fun r hr => by
    obtain ⟨a, b, hb, hab⟩ := (hR r).mp hr
    have h1 := congrArg (fun x => D i x) hab
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : D i r = (D i (aeval T a) - r * D i (aeval T b)) * (aeval T b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hNonDivNe b hb)]
      linear_combination h1
    rw [h2, hDerivPderiv, hDerivPderiv]
    exact R.mul_mem (R.sub_mem (hAevalMem _) (R.mul_mem hr (hAevalMem _))) (hInvMem b hb)
  refine ⟨D i, fun r hr => hValLeOne _ (hdR r hr), ?_, ?_⟩
  · refine ⟨max 1 (e.sup fun x => v (D i x)), fun b hb => ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
    · intro x hx
      exact le_max_of_le_right (Finset.le_sup (f := fun x => v (D i x)) (Finset.mem_coe.mp hx))
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact v.map_add_le hx hy
    · intro r x hx ih
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc v (algebraMap R K r) * v (D i x) ≤ 1 * max 1 (e.sup fun x => v (D i x)) :=
              mul_le_mul' (hValLeOne _ r.2) ih
          _ = _ := one_mul _
      · rw [map_mul]
        calc v x * v (D i (algebraMap R K r)) ≤ 1 * 1 :=
              mul_le_mul' (hBMem x ((hBe x).mpr hx)) (hValLeOne _ (hdR _ r.2))
          _ = 1 := one_mul _
          _ ≤ _ := le_max_left _ _
  · rw [hDerivPderiv]
    have h1 : v (aeval T (pderiv i q)) ≤ 1 := hValLeOne _ (hAevalMem _)
    have h2 : v (aeval T (pderiv i q))⁻¹ ≤ 1 := hValLeOne _ (hInvMem _ hi)
    rw [map_inv₀] at h2
    have h0 : v (aeval T (pderiv i q)) ≠ 0 := v.ne_zero_iff.mpr (hNonDivNe _ hi)
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr h0)).mp h2)

end ArithmeticResults.GeneratedCotangent2
