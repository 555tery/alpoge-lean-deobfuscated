/- Reading edition
Factors g ∘ p as p′ times a separable polynomial whose power is divisible by g ∘ p, using
root multiplicities at critical points.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private lemma deriv_mult_eq_comp_mult_sub_one {P Q : ℂ[X]} (hQ : Q.Separable)
    (hP : derivative P ≠ 0) {z : ℂ} (hz : (Q.comp P).IsRoot z) :
    (derivative P).rootMultiplicity z = (Q.comp P).rootMultiplicity z - 1 := by
  set α := P.eval z
  have hα : Q.IsRoot α := by simpa [IsRoot, eval_comp, α] using hz
  set g₁ := Q /ₘ (X - C α)
  have hQLe11 : (X - C α) * g₁ = Q := mul_divByMonic_eq_iff_isRoot.mpr hα
  have hg₁ : g₁.eval α ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
    have hsq : (X - C α) * (X - C α) ∣ Q := ⟨q, by rw [← hQLe11, hq]; ring⟩
    exact not_isUnit_X_sub_C α (hQ.squarefree _ hsq)
  have hPα : derivative (P - C α) = derivative P := by simp
  have hSubCNeZero : P - C α ≠ 0 := fun h ↦ hP (by rw [← hPα, h, derivative_zero])
  have hNotRootComp : ¬ (g₁.comp P).IsRoot z := by simpa [IsRoot, eval_comp] using hg₁
  have hGCompNeZero : g₁.comp P ≠ 0 := fun h ↦ hNotRootComp (by rw [h]; simp [IsRoot])
  have hF : Q.comp P = (P - C α) * g₁.comp P := by
    rw [← hQLe11, mul_comp, sub_comp, X_comp, C_comp]
  have hRoot5 : (P - C α).IsRoot z := by simp [IsRoot, α]
  rw [← hPα, derivative_rootMultiplicity_of_root hRoot5, hF,
    rootMultiplicity_mul (mul_ne_zero hSubCNeZero hGCompNeZero), rootMultiplicity_eq_zero hNotRootComp, add_zero]

theorem critical_value_factorization : CriticalValueFactorization := by
  intro p g hp hg hRoot6
  set φ := algebraMap ℚ ℂ
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [Ne, comp_eq_zero_iff, not_or, not_and]
    refine ⟨hg.ne_zero, fun _ h ↦ ?_⟩
    have := congrArg natDegree h
    rw [natDegree_C] at this
    omega
  set P := p.map φ
  set Q := g.map φ
  have hMapEq10 : (g.comp p).map φ = Q.comp P := Polynomial.map_comp _ _ _
  have hMapDerivative : (derivative p).map φ = derivative P := (derivative_map _ _).symm
  have hDerivativeRootComp : ∀ z, (derivative P).IsRoot z → (Q.comp P).IsRoot z := by
    intro z hz
    have := hRoot6 z (by rwa [aeval_def, eval₂_eq_eval_map, hMapDerivative])
    simpa [IsRoot, eval_comp, P, Q, φ, eval_map_algebraMap] using this
  have hP' : derivative P ≠ 0 := by rw [← hMapDerivative]; exact Polynomial.map_ne_zero hp'
  have hQ : Q.Separable := hg.map
  have hCompAux7 : Q.comp P ≠ 0 := by rw [← hMapEq10]; exact Polynomial.map_ne_zero hF0
  have key := fun z hz ↦ deriv_mult_eq_comp_mult_sub_one hQ hP' (z := z) hz
  have hdvd : derivative P ∣ Q.comp P := by
    classical
    rw [IsAlgClosed.dvd_iff_roots_le_roots hP' hCompAux7, Multiset.le_iff_count]
    intro z
    simp only [count_roots]
    by_cases hz : (derivative P).IsRoot z
    · rw [key z (hDerivativeRootComp z hz)]
      omega
    · rw [rootMultiplicity_eq_zero hz]
      omega
  obtain ⟨G, hG⟩ := (map_dvd_map' φ (x := derivative p) (y := g.comp p)).mp
    (by rw [hMapDerivative, hMapEq10]; exact hdvd)
  have hFG : Q.comp P = derivative P * G.map φ := by rw [← hMapEq10, hG, Polynomial.map_mul, hMapDerivative]
  have hGNonneg : G.map φ ≠ 0 := fun h ↦ hCompAux7 (by rw [hFG, h, mul_zero])
  have hMult : ∀ z, (G.map φ).rootMultiplicity z = if (Q.comp P).IsRoot z then 1 else 0 := by
    intro z
    have hm := rootMultiplicity_mul (x := z) (hFG ▸ hCompAux7)
    rw [← hFG] at hm
    split_ifs with hz
    · have h1 := key z hz
      have h2 : 0 < (Q.comp P).rootMultiplicity z := (rootMultiplicity_pos hCompAux7).2 hz
      omega
    · rw [rootMultiplicity_eq_zero hz] at hm
      omega
  refine ⟨G, hG, ?_, (g.comp p).natDegree, ?_⟩
  · classical
    rw [← separable_map φ, ← nodup_roots_iff_of_splits hGNonneg (IsAlgClosed.splits _),
      Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots, hMult]
    split_ifs <;> omega
  · classical
    rw [← map_dvd_map' φ, Polynomial.map_pow, hMapEq10,
      IsAlgClosed.dvd_iff_roots_le_roots hCompAux7 (pow_ne_zero _ hGNonneg), Multiset.le_iff_count]
    intro z
    rw [roots_pow, Multiset.count_nsmul, count_roots (G.map φ), hMult]
    split_ifs with hz
    · calc _ ≤ Multiset.card (Q.comp P).roots := Multiset.count_le_card _ _
        _ ≤ (Q.comp P).natDegree := card_roots' _
        _ = _ := by rw [← hMapEq10, natDegree_map, mul_one]
    · rw [count_roots, rootMultiplicity_eq_zero hz]
      simp

end ArithmeticResults
