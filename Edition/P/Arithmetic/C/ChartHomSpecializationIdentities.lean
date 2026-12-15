/- Reading edition
Computes the chart map on variables, clears denominators by powers of the base
denominator, and shows the specialized chart map agrees with specialized evaluation data
whenever ω specializes ζ.
-/

module
public import P.Arithmetic.F.FactorialCharacteristicAndFiberMaps

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.SpecializationChart
open MvPolynomial

theorem chartHom_X {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    chartHom V den num (X l) =
      toLocalizedQuotient3 V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [chartHom]

theorem exists_denominator_power_chart_eq {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      chartHom V (castPoly2 k den) (fun l => (num l).map (castPoly2 k)) (castPoly2 k F) *
          toLocalizedQuotient3 V (castPoly2 k den) (Polynomial.C (castPoly2 k den)) ^ e =
        toLocalizedQuotient3 V (castPoly2 k den) (G.map (castPoly2 k)) := by
  set L := toLocalizedQuotient3 V (castPoly2 k den)
  set specPoly := chartHom V (castPoly2 k den) (fun l => (num l).map (castPoly2 k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [specPoly, L]
  | add p q hp hq =>
    obtain ⟨e1, firstPoly, h1, hFirstAux⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * firstPoly + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at hFirstAux h2' ⊢
      linear_combination L (Polynomial.C (castPoly2 k den)) ^ e2 * hFirstAux + L (Polynomial.C (castPoly2 k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (castPoly2 k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (castPoly2 k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := LocalizedQuotient2 V (castPoly2 k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (castPoly2 k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, specPoly, chartHom_X] at h' ⊢
      linear_combination (L ((num l).map (castPoly2 k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (castPoly2 k den))) *
          L (Polynomial.C (castPoly2 k den))) * h' + L (G.map (castPoly2 k)) * L ((num l).map (castPoly2 k)) * hinv

theorem chartHom_specialize_eq {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : IsSpecializingMinimalPoly ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : PreservesIntegerPolynomialRoots ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hEvalF2 : aeval w F = evalAtParameters ζ t x Q) :
    chartHom (W.map (spec k ω)) (castPoly2 k den) (fun l => (num l).map (castPoly2 k)) (castPoly2 k F) =
      toLocalizedQuotient3 (W.map (spec k ω)) (castPoly2 k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := exists_denominator_power_chart_eq w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := toLocalizedQuotient3 V (castPoly2 k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with hHDef
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : evalAtParameters ζ t x H = 0 := by
    simp only [evalAtParameters] at hEvalF2
    simp only [evalAtParameters, hHDef, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← hEvalF2]
    linear_combination -hK
  have hWNeOne : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hDegLt := Polynomial.natDegree_modByMonic_lt H hW.1 hWNeOne
  have hModAdd := Polynomial.modByMonic_add_div H W
  have hR : evalAtParameters ζ t x (H %ₘ W) = 0 := by
    have e1 : evalAtParameters ζ t x H = evalAtParameters ζ t x (H %ₘ W) + evalAtParameters ζ t x W * evalAtParameters ζ t x (H /ₘ W) := by
      conv_lhs => rw [← hModAdd]
      simp only [evalAtParameters, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have hRemZero := hW.2.2.2 (H %ₘ W) hDegLt hR k ω hω
  have hLV : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have hLH : L (H.map (spec k ω)) = 0 := by
    rw [← hModAdd, Polynomial.map_add, hRemZero, zero_add, Polynomial.map_mul, map_mul, ← hV, hLV, zero_mul]
  have hHMap : H.map (spec k ω) =
      G.map (castPoly2 k) - Polynomial.C (castPoly2 k den) ^ e * Q.map (spec k ω) := by
    rw [hHDef, Polynomial.map_sub, Polynomial.map_mul, map_spec_rename_some, map_spec_rename_some,
      Polynomial.map_pow, Polynomial.map_C]
  rw [hHMap, map_sub, map_mul, map_pow, sub_eq_zero] at hLH
  rw [hLH, mul_comm (L (Polynomial.C (castPoly2 k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (castPoly2 k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := LocalizedQuotient2 V (castPoly2 k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (castPoly2 k den)))).pow e
  exact hu.mul_left_inj.mp hL

end ArithmeticCore.Specialization12.SpecializationChart
