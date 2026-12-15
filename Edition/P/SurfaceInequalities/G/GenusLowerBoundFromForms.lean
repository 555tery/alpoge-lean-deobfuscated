/- Reading edition
Shows polynomial reversal commutes with injective maps, a coprime derivative gives
formally unramified quotients, and three independent regular differentials force genus at
least three, then assembles the genus statement.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair

open SmoothCurveData AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem reverse_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem formallyUnramified_quotient_deriv {O : Type} [CommRing O] (b : O[X])
    (h : IsCoprime b (derivative b)) :
    Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {b, derivative b}) := by
  have htop : Ideal.span {b, derivative b} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := h
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have : Subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Module.subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) _⟩

theorem three_le_genus_of_forms (hb : CurveArithmeticPrerequisites) (C : SmoothCurveData ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : IsFunctionField2 ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ regularFormsAtAllValuationRings ℚ K) : 3 ≤ C.genus2 := by
  have hfg := hb.hArithmeticData2
  have : FiniteDimensional ℚ (regularFormsAtAllValuationRings ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (regularFormsAtAllValuationRings ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : regularFormsAtAllValuationRings ℚ K)) :=
      LinearIndependent.of_comp (regularFormsAtAllValuationRings ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (regularFormsAtAllValuationRings ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.hCoefficients ℚ C.field K e _).1 hK'
  have hC4 := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold SmoothCurveData.genus2
  rw [hw, hC4.2]
  exact h3

theorem genus_bound_assembly : ModelAtOneNotZeroReduction := by
  intro hb hRecover hField hWitnessData hCurveAux3
  obtain ⟨O, hDVR, a, hO, h2, hMon, hdeg, hSqLe11, hsq, hRangeMem, hunr, hcop, hRoot5, hc0, hc1⟩ := hWitnessData
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    hField (a.map O.subtype) hSqLe11 (by rw [hMon.natDegree_map, hdeg])
  have hn1 : NodalClosureChart O x a := hRecover ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [hMon.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : NodalClosureChart O x⁻¹ a.reverse := hRecover ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← reverse_map hinj]; exact hdr) hRangeMem
    ⟨0, by rw [coeff_zero_reverse, hMon.leadingCoeff]; exact isUnit_one⟩
    (formallyUnramified_quotient_deriv _ hcop)
  obtain ⟨C, 𝒳, hCurve, t, i, ⟨e⟩, hiff⟩ := hCurveAux3 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, hCurve, t, i, hO, three_le_genus_of_forms hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨hCLe2, hcBound2⟩ ⟨hTranslatedDist, hDAux11⟩
    rw [hRoot5 k c hCLe2 hcBound2, hRoot5 k d hTranslatedDist hDAux11]
  · rw [hiff]
    intro h
    have h0 : (0 : IsLocalRing.ResidueField O) ∈
        {c : IsLocalRing.ResidueField O | aeval c a = 0 ∧ aeval c (derivative a) = 0} := by
      constructor
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hc0
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff, coeff_derivative]
        exact Ideal.mul_mem_right _ _ (by simpa using hc1)
    have hle := h (IsLocalRing.ResidueField O)
    have hempty := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (by simpa using hle))
    rw [hempty] at h0
    exact h0

end ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair
