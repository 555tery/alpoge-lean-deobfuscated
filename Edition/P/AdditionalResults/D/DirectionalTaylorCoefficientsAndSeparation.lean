/- Reading edition
Computes directional Taylor coefficients, proves that Taylor expansion annihilates curve
relations, and separates distinct lattice classes using Weierstrass coordinates under an
injectivity hypothesis.
-/

import Mathlib
import P.AdditionalResults.D.DividedDerivationTaylorHom
import P.AdditionalResults.S.ShiftedCubicsAndStabilizerCoordinates
import P.AdditionalResults.W.WeightedSeriesIdealsAndApproximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation

open MvPowerSeries CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.TaylorSeries2 CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

noncomputable section

section CMFieldProperties2

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem multi_deriv_zero_index : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), multiDeriv δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [multi_deriv_fin_succ]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, multi_deriv_zero_index]
    rfl

theorem multiDeriv_single : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    multiDeriv δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [multi_deriv_fin_succ]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, multi_deriv_zero_index, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, multiDeriv_single]
      rfl

theorem iterate_derivation_zero (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, iterate_derivation_zero D k]

theorem multiDeriv_eq_zero : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → multiDeriv δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [multi_deriv_fin_succ]
    by_cases ht : μ.tail = 0
    · rw [ht, multi_deriv_zero_index]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, iterate_derivation_zero]
    · rw [multiDeriv_eq_zero (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), iterate_derivation_zero]

end CMFieldProperties2

variable {l : ℂ} (Λ : PeriodData l) {m : ℕ}

def constrainedValue (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : ArithmeticCompatibleForms →+* MvPowerSeries (Fin m) ℂ :=
  taylorSeriesRingHom (fun j => Λ.coordWeight (u j)) (MvPolynomial.aeval (Λ.energy w)).toRingHom

theorem taylor_hom_apply_eq_series (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) :
    constrainedValue Λ u w b = directionalTaylorSeries Λ u w b := rfl

theorem coeff_directional_taylor_hom (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (μ : Fin m →₀ ℕ) :
    coeff μ (constrainedValue Λ u w b) =
      MvPolynomial.aeval (Λ.energy w) (dividedMultiDeriv (fun j => Λ.coordWeight (u j)) μ b) :=
  coeff_taylor_series3 _ _ _ _

theorem smul9 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : ArithmeticCompatibleForms) :
    constrainedValue Λ u w (c • b) = c • constrainedValue Λ u w b := by
  ext μ
  rw [coeff_directional_taylor_hom, divided_multi_deriv_smul, map_smul, coeff_smul, coeff_directional_taylor_hom, smul_eq_mul]

theorem constant_coeff_directional_taylor (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) :
    constantCoeff (constrainedValue Λ u w b) = MvPolynomial.aeval (Λ.energy w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_directional_taylor_hom, dividedMultiDeriv]
  simp [multi_deriv_zero_index]

theorem linear_coeff_directional_taylor (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (k : Fin m) :
    coeff (Finsupp.single k 1) (constrainedValue Λ u w b) = MvPolynomial.aeval (Λ.energy w) (Λ.coordWeight (u k) b) := by
  rw [coeff_directional_taylor_hom, dividedMultiDeriv, multiDeriv_single]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem derivation_curve_eq_zero (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.coordWeight v (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, directional_deriv_y, directional_deriv_x]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem eval_curve_relation_eq_zero (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.matrixBlock i).lattice) :
    MvPolynomial.aeval (Λ.energy w) (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [conicParam, periodVariable, MvPolynomial.aeval_X, uniformization_x_coordinate, uniformization_y_coordinate, Polynomial.coe_aeval_eq_eval]
  rw [PeriodData.toPoint2, PeriodData.shiftedWeierstrassX3, PeriodData.weierstrassY3, shifted_cubic_eval_weierstrass _ _ _ hw, sub_self]

theorem taylor_curve_relation_eq_zero (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.matrixBlock i).lattice) :
    constrainedValue Λ u w (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
  ext μ
  rw [coeff_directional_taylor_hom, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [dividedMultiDeriv, multi_deriv_zero_index, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact eval_curve_relation_eq_zero Λ w i hw
  · rw [dividedMultiDeriv, multiDeriv_eq_zero _ μ _ hμ (fun k => derivation_curve_eq_zero Λ _ i), smul_zero, map_zero]

theorem not_mem_of_two_mul_not_mem (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem deriv_p_ne_zero_of_double_off_lattice (hinj : WeierstrassPairInjectiveModLattice) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := not_mem_of_two_mul_not_mem L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem exists_separating_curve_coordinate (hinj : WeierstrassPairInjectiveModLattice) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ coordinateSubspace J) (hγ' : γ' ∈ coordinateSubspace J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.matrixBlock i).lattice)
    (hNotMem35 : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.matrixBlock i).lattice)
    (hdist : γ - γ' ∈ coordinateLattice Λ J → γ = γ') (hNonzero : γ ≠ γ') :
    ∃ i ∈ J, Λ.shiftedWeierstrassX3 i (p1 i + γ i) ≠ Λ.shiftedWeierstrassX3 i (p1 i + γ' i) ∨
      Λ.weierstrassY3 i (p1 i + γ i) ≠ Λ.weierstrassY3 i (p1 i + γ' i) := by
  by_contra hEvalZero34
  push Not at hEvalZero34
  apply hNonzero
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.matrixBlock i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := hEvalZero34 i hi
      have hx' : PeriodPair.weierstrassP (Λ.matrixBlock i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.matrixBlock i) (p1 i + γ' i) := by
        simpa [PeriodData.shiftedWeierstrassX3] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (p1 i + γ' i) := by
        simpa [PeriodData.weierstrassY3] using hy
      have := hinj _ _ _ (hoff i hi) (hNotMem35 i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.matrixBlock i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation
