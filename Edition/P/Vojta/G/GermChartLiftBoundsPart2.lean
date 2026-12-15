/- Reading edition
Shows renaming preserves coefficient norms and kills partial derivatives in unused
variables, bounds coefficient heights and growth iterates by size, and combines these to
prove a germ chart lifting statement.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.E.EtaleSizeBoundsByGenericElimination
import P.Vojta.R.RationalPolynomialDenominatorBounds
import P.Vojta.G.GenericRootSpecialization

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5)
open Fintype (card)

namespace GermChartLift

theorem pderiv_rename_of_not_mem_range2 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem coeffL1Norm_rename {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
  classical
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem polynomial_bound_mono {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem univariate_coefficient_bound_mono {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : UnivariateCoefficientBound g P)
    (hg : g ≤ g') : UnivariateCoefficientBound g' P :=
  ⟨h.1.trans hg, fun k => polynomial_bound_mono (h.2 k) hg⟩

theorem eval_coeff_poly_derivative_ne_zero_of_minimal {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hWMonic4 : W.Monic) (hEvalZero38 : evalCoeffPoly c T ϑ W = 0)
    (hBelowFind : ArithmeticCore.V.Derivations2.IsMinimalForEvaluation c T ϑ W) : evalCoeffPoly c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hWOne : W = 1 := hWMonic4.natDegree_eq_zero.1 (by omega)
    subst hWOne
    simp [evalCoeffPoly] at hEvalZero38
  have := hBelowFind _ (Polynomial.degree_derivative_lt hWMonic4.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hWMonic4.coeff_natDegree, one_mul] at this
  simp only [evaluationHom2, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem card_support_index_le_pow {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (haLeD : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (RegularSystemValueReduction.ConstraintCoeffIndex φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (RegularSystemValueReduction.support_card_le_of_degree_sum_le _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem ht_coeff_le_of_coeff_l1_norm_le_pow {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : coeffNatAbsSum5 P ≤ X ^ D) (m : τ →₀ ℕ) :
    StatementData.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := RationalPolynomialBounds.ht_int_cast_le_log_of_nat_abs_le _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem growth_iterate_le_size (hGrowthProps : GrowthIterationProperties) (a L D g : ℕ) (hD : D = size (L + endpointCutWeight a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (baseGrowth a)^[729] g * (g * D + 2) ≤ size (L + 2 * endpointCutWeight a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + 1) := RegularSystemValueReduction.add_le_double_pow_succ hD0 Nat.one_le_two_pow
  have hEvalNe : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + 1 + (a + 1)) :=
    RegularSystemValueReduction.pow_le_double_pow_add hD1 Nat.lt_two_pow_self.le
  have hArith2 : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (RegularSystemValueReduction.double_pow_mono (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1) := by
    rw [hg]; exact RegularSystemValueReduction.mul_le_double_pow_succ (hEvalNe.trans (RegularSystemValueReduction.double_pow_mono (by omega))) hArith2
  have hKey : D ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1) := hD0.trans (RegularSystemValueReduction.double_pow_mono (by omega))
  have hEq3 : g * D ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1 + 1) := RegularSystemValueReduction.mul_le_double_pow_succ hg1 hKey
  have h2 : 2 ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1 + 1) :=
    (RegularSystemValueReduction.le_double_pow_self 2).trans (RegularSystemValueReduction.double_pow_mono (by omega))
  have hgDTower : g * D + 2 ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1 + 1 + 1) := RegularSystemValueReduction.add_le_double_pow_succ hEq3 h2
  have ha : a ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1) :=
    (RegularSystemValueReduction.le_double_pow_self a).trans (RegularSystemValueReduction.double_pow_mono (by omega))
  have haAux : a + g ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1 + 1) := RegularSystemValueReduction.add_le_double_pow_succ ha hg1
  have hTowerBound3 : a + g + 2 ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1 + 1 + 1) := RegularSystemValueReduction.add_le_double_pow_succ haAux h2
  have hExp : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have CanMatch : (baseGrowth a)^[729] g ≤ 2 ^ 2 ^ (L + endpointCutWeight a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((hGrowthProps a).2.1 729 g).trans (RegularSystemValueReduction.pow_le_double_pow_add hTowerBound3 hExp)
  have hfin := RegularSystemValueReduction.mul_le_double_pow_succ CanMatch (hgDTower.trans (RegularSystemValueReduction.double_pow_mono (by omega)))
  refine hfin.trans (RegularSystemValueReduction.double_pow_mono ?_)
  have hc : endpointCutWeight a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ endpointCutWeight a 2 := by rw [hc]; nlinarith
  omega

end GermChartLift

open GermChartLift in
theorem germ_chart_lift : GermChartLift := by
  classical
  intro hGrowthProps hgen hreg hOneLe growthLabelVertex F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have hLimitEq : a ≤ L := hR.2.1
  obtain ⟨-, hRestriction3, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have hYSimplex : ∀ b, 𝒢.weightedSimplex X L (y b) := fun b => (hRestriction3 hX).2 _
  have hDerivative : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 hNatDegEq using fun l : σ ⊕ Fin r =>
    (hOneLe F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind hYSimplex (hU.2 l).1 (hDerivative (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have hVectorAux2 : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have hInjective16 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have hValZero : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, hVectorAux2 l]; exact hP0 l
  have hPderivNe : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (hInjective16 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, hVectorAux2 l] at h0
    apply hNatDegEq l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (aeval_mem_and_val_aeval12 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, val_zero2] at this
    exact this.symm
  have hVanish27 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine pderiv_rename_of_not_mem_range2 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have hLimit : IsRegularSystemAt T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact hValZero i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (hPderivNe l hl)
        · intro l' _ hl'
          by_cases hlPrimeMemT : l' ∈ T
          · rw [hw l' hlPrimeMemT, zero_mul]
          · rw [pderiv_map, hcast, hVanish27 l hl l' hl' hlPrimeMemT, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + endpointCutWeight a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have haLeD : a ≤ D := hLimitEq.trans ((le_size L).trans (by rw [hD]; exact size_mono10 (by omega)))
  have hdeg : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, coeffNatAbsSum5 (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, coeffNatAbsSum5]
    · rw [hφ o ho, coeffL1Norm_rename (hInjective16 o ho), hD]; exact (hPs o).2
  have hcard : card (RegularSystemValueReduction.ConstraintCoeffIndex φ) ≤ g :=
    (card_support_index_le_pow φ hι haLeD hdeg).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have hIotaEq5 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hBounded3 : ∀ o, Bounded2 g (RegularSystemValueReduction.generic2 φ o) := fun o =>
    polynomial_bound_mono (RegularSystemValueReduction.bounded_generic_of_total_degree_le φ a D hIotaEq5 o (hdeg o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have hRegularSystem : IsRegularSystemAt (Finset.univ.map e')
      (fun i => subst (fun k => (RegularSystemValueReduction.constraintCoeffs φ k : ℚ)) (RegularSystemValueReduction.generic2 φ i)) ξ := by
    simp only [RegularSystemValueReduction.subst_constraint_coeffs_generic]; exact hLimit
  have hAlgIndep4 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', rankIndex, θ, W, B, A, hParamData, hθ, hFrame, hBb, hAStep, hWMonic4, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (RegularSystemValueReduction.ConstraintCoeffIndex φ) (σ ⊕ Fin r) (fun k => (RegularSystemValueReduction.constraintCoeffs φ k : ℚ)) e'
      (fun l => RegularSystemValueReduction.generic2 φ l) ξ hι hcard hBounded3 hRegularSystem hAlgIndep4
  obtain ⟨hEvalZero38, hBelowFind, hB0, hAx⟩ := hlast
  generalize hG : (baseGrowth a)^[729] g = G at hParamData hθ hFrame hBb hAStep
  have hLinearGrowth := growth_iterate_le_size hGrowthProps a L D g hD hg
  rw [hG] at hLinearGrowth
  have hN : G ≤ size (L + 2 * endpointCutWeight a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hLinearGrowth
  have hAevalZero2 : evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact hEvalZero38
  have hMinAlong : ArithmeticCore.V.Derivations2.IsMinimalForEvaluation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact hBelowFind
  have hFactor9 : evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have hCoordEq6 : ∀ l, evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have hOneLeTwiceLogX : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hLogNonneg : 0 ≤ Real.log X := by linarith
  have hSumLe3 : ∑ k, StatementData.ht ((RegularSystemValueReduction.constraintCoeffs φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, StatementData.ht ((RegularSystemValueReduction.constraintCoeffs φ k : ℤ) : ℚ) ≤ ∑ _k : RegularSystemValueReduction.ConstraintCoeffIndex φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => ht_coeff_le_of_coeff_l1_norm_le_pow (by omega) (hnorm k.1) k.2
      _ = card (RegularSystemValueReduction.ConstraintCoeffIndex φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) hLogNonneg)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, StatementData.ht ((RegularSystemValueReduction.constraintCoeffs φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * endpointCutWeight a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLinearGrowth) hLogNonneg
  have hHeight : ∀ k, StatementData.ht (c' k) ≤ (size (L + 2 * endpointCutWeight a 2) : ℝ) * Real.log X := fun k =>
    (hParamData.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have hThetaBound12 : 𝒢.weightedSimplex X (L + 3 * endpointCutWeight a 2) (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := growthLabelVertex F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * endpointCutWeight a 2) c' ξ θ hsa (by omega) hX (by omega)
      (hParamData.2.1.trans hN) hHeight (fun l => 𝒢.weightedSimplex_mono2 (by omega) le_rfl (by omega) (hU.2 l).1) (polynomial_bound_mono hθ hN)
    rwa [show L + 2 * endpointCutWeight a 2 + endpointCutWeight a 2 = L + 3 * endpointCutWeight a 2 by ring] at h
  have hXiNeZero : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact val_zero2 𝒢.z)
  have hCoord : ∀ l, ScaledEmbedding.coord2 (⟨W, B, A, hWMonic4⟩ : ScaledEmbedding γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show evalCoeffPoly _ _ _ (A l) / evalCoeffPoly _ _ _ B = ξ l
    rw [← hCoordEq6 l, mul_div_cancel_left₀ _ hFactor9]
  refine ⟨γ', hγ', ⟨W, B, A, hWMonic4⟩, c', evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨hParamData.2.1.trans hN, univariate_coefficient_bound_mono hFrame hN, univariate_coefficient_bound_mono hBb hN, fun l => univariate_coefficient_bound_mono (hAStep l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, hHeight, hThetaBound12,
    ⟨hind, hMinAlong, ⟨hAevalZero2, eval_coeff_poly_derivative_ne_zero_of_minimal _ _ _ hWMonic4 hAevalZero2 hMinAlong, fun l => by rw [hCoord l]; exact hXiNeZero l⟩,
      funext hCoord⟩, fun ρ hρ => GenericSpecialization.is_standard_of_generic_chart _ ρ c' e ξ _ hAlgIndep4 hBelowFind hEvalZero38 hB0 hAx hρ⟩

end ArithmeticCore.V.AtlasAssembly
