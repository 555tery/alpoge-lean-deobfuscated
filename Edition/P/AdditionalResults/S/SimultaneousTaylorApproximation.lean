/- Reading edition
Uses independent directions and nonvanishing Weierstrass derivatives to interpolate power
series modulo ideal powers at finitely many distinct lattice classes with an explicit
weight bound.
-/

import Mathlib
import P.AdditionalResults.C.CoordinateWeightedPolynomialFiltration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation

open MvPowerSeries CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.TaylorSeries2 CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

noncomputable section

theorem exists_dot_products_of_independent {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : PeriodData l) {m : ℕ}

theorem linear_coeff_taylor_x_sub_constant (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (constrainedValue Λ u w (periodVariable i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (w i) := by
  rw [linear_coeff_directional_taylor, map_sub, directional_deriv_x, show (MvPolynomial.C c : ArithmeticCompatibleForms) = algebraMap ℂ ArithmeticCompatibleForms c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, conicParam, MvPolynomial.aeval_X, uniformization_y_coordinate]
  simp only [PeriodData.weierstrassY3, smul_eq_mul, map_ofNat]
  ring

theorem constant_coeff_taylor_centered_x (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (constrainedValue Λ u w (periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i (w i)))) = 0 := by
  rw [constant_coeff_directional_taylor, map_sub, periodVariable, MvPolynomial.aeval_X, uniformization_x_coordinate, MvPolynomial.aeval_C]
  simp

theorem centered_x_span_mod_ideal_sq (hinj : WeierstrassPairInjectiveModLattice) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ coordinateSubspace J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.matrixBlock i).lattice) :
    ∀ r ∈ hSupportCond m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • constrainedValue Λ u w (periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i (w i))) ∈ hSupportCond m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := exists_dot_products_of_independent u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (w i), mem_ideal_sq_of_zero_constant_linear _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • constrainedValue Λ u w (periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, constant_coeff_taylor_centered_x, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, linear_coeff_taylor_x_sub_constant]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := deriv_p_ne_zero_of_double_off_lattice hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem exists_local_taylor_approximation (hinj : WeierstrassPairInjectiveModLattice) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ coordinateSubspace J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.matrixBlock i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ SampleDomain J (2 * n), f - constrainedValue Λ u w q ∈ hSupportCond m ^ n :=
  approximate_of_span_mod_ideal_sq (constrainedValue Λ u w) (smul9 Λ u w) (SampleDomain J) (one_mem_weighted_span_zero J) (weighted_span_mono J) (mul_mem_weighted_span J) J
    (fun i => periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i (w i)))
    (fun i hi => Submodule.sub_mem _ (x_mem_weighted_span_two J i hi) (constant_mem_weighted_span J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (constant_coeff_taylor_centered_x Λ u w i))
    (centered_x_span_mod_ideal_sq Λ hinj J u hu hli w hw)

theorem exists_simultaneous_taylor_approx (hinj : WeierstrassPairInjectiveModLattice) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ coordinateSubspace J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (hSymplectic : ∀ γ ∈ Γ, γ ∈ coordinateSubspace J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinateLattice Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.matrixBlock i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ SampleDomain J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - constrainedValue Λ u (p1 + γ) q ∈ hSupportCond m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ SampleDomain J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      constrainedValue Λ u (p1 + γ') g ∈ hSupportCond m ∧ constantCoeff (constrainedValue Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := exists_separating_curve_coordinate Λ hinj J p1 γ γ' (hSymplectic γ hc.1) (hSymplectic γ' hc.2.1)
        (fun i hi => not_mem_of_two_mul_not_mem _ _ (h2 γ hc.1 i hi))
        (fun i hi => not_mem_of_two_mul_not_mem _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ SampleDomain J 3, MvPolynomial.aeval (Λ.energy (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.energy (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨periodVariable i, weighted_span_mono J (by norm_num) (x_mem_weighted_span_two J i hi), ?_⟩
          rw [periodVariable, MvPolynomial.aeval_X, MvPolynomial.aeval_X, uniformization_x_coordinate, uniformization_x_coordinate]
          exact h
        · refine ⟨conicParam i, y_mem_weighted_span_three J i hi, ?_⟩
          rw [conicParam, MvPolynomial.aeval_X, MvPolynomial.aeval_X, uniformization_y_coordinate, uniformization_y_coordinate]
          exact h
      obtain ⟨V, hV, hNonzero⟩ := key
      set a := MvPolynomial.aeval (Λ.energy (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.energy (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := mul_mem_weighted_span J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (constant_mem_weighted_span J 0 _)
          (Submodule.sub_mem _ hV (constant_mem_weighted_span J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, constant_coeff_directional_taylor, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [constant_coeff_directional_taylor, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr hNonzero)
    · exact ⟨1, weighted_span_mono J (Nat.zero_le 3) (one_mem_weighted_span_zero J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G hSeparates2 hG using hsep
  set e : (Fin 4 → ℂ) → ArithmeticCompatibleForms := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have hEMemIdeal : ∀ γ, e γ ∈ SampleDomain J (3 * n * Γ.card) := by
    intro γ
    have := prod_mem_weighted_span J (3 * n) (Γ.erase γ) _ (fun γ' _ => pow_mem_weighted_span J 3 _ (hSeparates2 γ γ') n)
    exact weighted_span_mono J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have hOffDiagMemPow : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → constrainedValue Λ u (p1 + γ') (e γ) ∈ hSupportCond m ^ n := by
    intro γ hγ γ' hγ' hNonzero
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨hNonzero.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' hNonzero).1 n
  have hDiagUnit : ∀ γ ∈ Γ, IsUnit (constrainedValue Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ SampleDomain J (2 * n), γ ∈ Γ →
      t γ - constrainedValue Λ u (p1 + γ) q * constrainedValue Λ u (p1 + γ) (e γ) ∈ hSupportCond m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := hDiagUnit γ hγ
      obtain ⟨q, hq, hqm⟩ := exists_local_taylor_approximation Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - constrainedValue Λ u (p1 + γ) q * constrainedValue Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - constrainedValue Λ u (p1 + γ) q) * constrainedValue Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q hQ2 hQ using hloc
  refine ⟨∑ hGammaNonneg16 ∈ Γ, Q hGammaNonneg16 * e hGammaNonneg16, Submodule.sum_mem _ fun hGammaNonneg16 _ =>
    mul_mem_weighted_span J _ _ _ _ (hQ2 hGammaNonneg16) (hEMemIdeal hGammaNonneg16), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun hGammaNonneg16 hIndexMem => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (hOffDiagMemPow hGammaNonneg16 (Finset.mem_of_mem_erase hIndexMem) γ hγ
    (Finset.ne_of_mem_erase hIndexMem))

end

end CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation
