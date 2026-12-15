/- Reading edition
Proves rigidity of two polynomial relations for absolutely irreducible curves in
characteristic zero and constructs bounded nontrivial witnesses from factorizations in
sufficiently large characteristic.
-/

import P.ExplicitBounds.W.WeightedDegreeBoundsForMonicFactors
import P.ExplicitBounds.I.InfinitesimalDerivativeRigidity
import P.ExplicitBounds.B.BivariateCoefficientVectorEncoding

noncomputable section

namespace ArithBounds.Curves2

open Polynomial

private theorem bidegree_bound_of_weighted_bound {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : HasWeightedDegreeBound a n u)
    (hA : u.natDegree ≤ A) : HasBidegreeBound A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem bidegree_bound_derivative {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : HasBidegreeBound A T u) : HasBidegreeBound (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative2.2⟩

theorem char_zero_irreducible_relations :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → SatisfiesDifferentialEquation G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G hGMonic hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := hGMonic.map _
  have hMappedNatDegree : (G.map (mapRingHom ι)).natDegree = N := by rw [hGMonic.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero_of_monic hmb (by omega) (by rw [hMappedNatDegree]; exact_mod_cast (by omega : N ≠ 0))
  have hDerivativeDegreeLe : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [hMappedNatDegree])
  constructor
  · intro u w hu hR
    have hRb := differential_equation_map ι hR
    obtain ⟨scalar, hcb⟩ := infinitesimal_rigidity_mod_irreducible (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have hMappedUEq : u.map (mapRingHom ι) = C (C scalar) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [hMappedNatDegree]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans hDerivativeDegreeLe))) (by omega)
    have hDerivativeCoeff : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, hGMonic.coeff_natDegree,
        one_mul]
    have hCoeffEq := congrArg (fun q => (q.coeff (N - 1)).coeff 0) hMappedUEq
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, hDerivativeCoeff, Polynomial.map_natCast,
      natCast_coeff_zero] at hCoeffEq
    have hCastNNeZero : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have hScalarEqMapC : scalar = ι c := by
      rw [map_div₀, hCoeffEq, map_natCast, mul_div_cancel_right₀ scalar (by exact_mod_cast hCastNNeZero)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← hScalarEqMapC, ← derivative_map]
      exact hMappedUEq
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [SatisfiesDifferentialEquation, iteratedWronskian, hu', infinitesimal_derivation_const_mul] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left hGMonic.ne_zero
  · intro x y hy hxy
    have hMappedCombination : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination hMappedCombination⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [hMappedNatDegree]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right hGMonic.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem factorization_has_bounded_witness :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      HasWeightedDegreeBound a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], HasBidegreeBound (N - 1) (a * N) u ∧ HasBidegreeBound (2 * N) (2 * a * N) w ∧
        SatisfiesDifferentialEquation G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], HasBidegreeBound (N - 1) (a * N) x ∧ HasBidegreeBound (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 hOneLeK hKBound hN hpBound hwt
  have hDegreeSum : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨hFactorLeft, hFactorRight⟩ := weighted_factors_holds K a N G G₁ G₂ hG h1 h2 hN hwt
  have hLeftWeight : HasBidegreeBound G₁.natDegree (a * G₁.natDegree) G₁ := bidegree_bound_of_weighted_bound hFactorLeft le_rfl
  have hRightWeight : HasBidegreeBound G₂.natDegree (a * G₂.natDegree) G₂ := bidegree_bound_of_weighted_bound hFactorRight le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, hDegreeSum]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero_of_monic (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) hpBound)
  refine ⟨hg, ?_⟩
  have bG : HasBidegreeBound N (a * N) G := by rw [hG, ← hDegreeSum, mul_add]; exact hLeftWeight.mul hRightWeight
  have hLeftDerivative := bidegree_bound_derivative hLeftWeight
  have hRightDerivative := bidegree_bound_derivative hRightWeight
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, hRightDerivative.neg2.mono (by omega) (by omega),
      (hRightWeight.const_mul3 _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (derivative_ne_zero_of_monic h2 hKBound (hcast _ hKBound (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := differential_equation_of_product G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (hLeftDerivative.mul hRightWeight).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have hGDerivative := bG.derivative2
    have hGAuxiliary := bG.coeffDerivative
    have hCrossWeight : HasBidegreeBound N (a * N) (derivative G₂ * coeffDerivative G₁ -
        coeffDerivative G₂ * derivative G₁) :=
      ((hRightWeight.derivative2.mul hLeftWeight.coeffDerivative).mono (by omega) (by omega)).sub2
        ((hRightWeight.coeffDerivative.mul hLeftWeight.derivative2).mono (by omega) (by omega))
    have hBracketWeight : ∀ {A T : ℕ} {v : K[X][X]}, HasBidegreeBound A T v →
        HasBidegreeBound (N + A) (a * N + T) (mixedWronskian G v) := fun hWeight =>
      (hGDerivative.mul hWeight.coeffDerivative).sub2 (hGAuxiliary.mul hWeight.derivative2)
    have hDoubleWeight : 2 * a * N = a * N + a * N := by ring
    have t1 := ((hLeftWeight.derivative2.mul hRightWeight.derivative2).mul hCrossWeight).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (hRightWeight.derivative2.mul (hBracketWeight hLeftWeight.derivative2)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have hDerivativeProductBound := (hLeftWeight.derivative2.mul (hBracketWeight hRightWeight.derivative2)).mono (A' :=
        2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.neg2.add t2).sub2 hDerivativeProductBound

end ArithBounds.Curves2
