/- Reading edition
Combines elimination to the lowest Witt layer, supported ideal-power reduction, and
Frobenius extraction to derive the elimination bound over algebraically closed fields.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.W.WeightedWittEliminationIdeals

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem card_constant_depth_witt_coords (r n : ℕ) : Fintype.card (CoordIndex (constantDepth r n)) = r * n := by
  let e : CoordIndex (constantDepth r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weight_eq_index_weight_mul_pow (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : WittMultiIndex (constantDepth r (m + 1))) :
    (weight (fun v : CoordIndex (constantDepth r (m + 1)) => p ^ v.1.2) a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, coordWeight, Pi.one_apply, one_mul, constantDepth]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem eliminationOverAlgebraicClosure : ClosedEliminationOfBasePower := by
  intro hExistsR hExistsG low p _ K _ _ _ r m N Q γ hN hp hQ hγ hGammaBound
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hFactPowLeP : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold certificateDegreeBound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hQMem : Q ∈ weightAtMost p _ K 1 (N : ℕ) := mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hγ a ha).le.trans hGammaBound
  obtain ⟨ρ, R, hρ, hRBound, hRs, hR, hRScale⟩ :=
    hExistsR p K r m Q N 1 (N + 1) hQ hQMem Nat.one_pos hN (by rw [mul_one]) hFactPowLeP
  set w : CoordIndex (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hRScaled : HasWeightBound w R (c * ρ) := by
    intro a ha
    have h1 := mem_weightAtMost_iff.1 hRScale a ha
    have h2 := weight_eq_index_weight_mul_pow p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hGSpec2, hGProp, hGBound, hEvalZero⟩ := hExistsG p (CoordIndex (constantDepth r (m +
      1))) K w _ _ R ρ c hρ hRBound hRs hR hRScaled
  have hGSupportWeight : ∀ a ∈ G.support, indexWeight p 1 a ≤ certificateDegreeBound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (CoordIndex (constantDepth r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (hEvalZero a ha)
    rw [weight_eq_index_weight_mul_pow p a, card_constant_depth_witt_coords, hc] at h1
    unfold certificateDegreeBound
    push_cast at h1 ⊢
    have h2 : indexWeight p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hGSpec2
  set G' := PolynomialElimination.comp p _ K (indexWeight p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if indexWeight p 1 a = indexWeight p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', PolynomialElimination.comp, coeff_weightedHomogeneousComponent]
    rfl
  have hGPrimeNeZero : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hGPrimeMem : G' ∈ exactWeight p _ K 1 (indexWeight p 1 a₀) := by
    refine mem_exactWeight_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hGPrimeSupported : G' ∈ supported K {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hGProp ⊢
    intro v hvMemVars
    obtain ⟨d, hd, hdvNeZero⟩ := (mem_vars_iff_mem_support v).1 hvMemVars
    exact hGProp ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hdvNeZero⟩)
  have hGPrimeMemQ : G' ∈ derivativeIdeal p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := PolynomialElimination.comp_mul_mem_span_of_elimination (δ := indexWeight p 1 a₀) hγ hGBound 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (derivativeIdeal p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (PolynomialElimination.D_mem_eliminationSpace hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hLowSpec⟩ := low p K r m G' (indexWeight p 1 a₀) hGPrimeNeZero hGPrimeSupported hGPrimeMem
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hGSupportWeight a₀ ha₀)
  · rw [hLowSpec]
    refine PolynomialElimination.eliminationSpace_mono ?_ Q (PolynomialElimination.D_mem_of_mem_eliminationSpace hGPrimeMemQ I)
    push_cast
    linarith

end ArithmeticCore.PolynomialElimination
