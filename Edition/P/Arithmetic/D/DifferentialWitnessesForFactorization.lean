/- Reading edition
Derives differential identities and bidegree bounds to construct witnesses from
factorizations and establish rigidity for absolutely irreducible polynomials in
characteristic zero.
-/

import P.Arithmetic.F.FactorizationDetectionMatrices

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem coeff_inner_derivative2 (u : K[X][X]) (i : ℕ) : (hTDep u).coeff i = derivative (u.coeff i) := by
  unfold hTDep
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem inner_derivative_add2 (u v : K[X][X]) : hTDep (u + v) = hTDep u + hTDep v := by
  ext1 i; simp only [coeff_inner_derivative2, coeff_add, derivative_add]

private theorem inner_derivative_mul2 (u v : K[X][X]) : hTDep (u * v) = hTDep u * v + u * hTDep v := by
  ext1 i
  simp only [coeff_inner_derivative2, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem inner_derivative_scalar (c : K) : hTDep (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [coeff_inner_derivative2, coeff_C, coeff_zero]; split_ifs <;> simp

theorem map_inner_derivative2 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (hTDep u).map (mapRingHom f) = hTDep (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, coeff_inner_derivative2, coe_mapRingHom, derivative_map]

private theorem curve_derivation_mul (G u v : K[X][X]) : wronskianBracket G (u * v) = wronskianBracket G u * v + u * wronskianBracket G v := by
  simp only [wronskianBracket, inner_derivative_mul2, derivative_mul]; ring

theorem curve_derivation_scalar_mul (G u : K[X][X]) (c : K) : wronskianBracket G (C (C c) * u) = C (C c) * wronskianBracket G u := by
  rw [curve_derivation_mul]; simp only [wronskianBracket, inner_derivative_scalar, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem map_curve_derivation {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (wronskianBracket G u).map (mapRingHom f) = wronskianBracket (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [wronskianBracket, Polynomial.map_sub, Polynomial.map_mul, map_inner_derivative2, derivative_map]

theorem differential_relation_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : DifferentialRelation G u w) :
    DifferentialRelation (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold DifferentialRelation at h ⊢
  rw [derivative_map, ← map_curve_derivation, ← map_curve_derivation, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem differential_relation_of_product (G₁ G₂ : K[X][X]) :
    DifferentialRelation (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * hTDep G₁ - hTDep G₂ * derivative G₁))) +
        derivative G₂ * wronskianBracket (G₁ * G₂) (derivative G₁) - derivative G₁ * wronskianBracket (G₁ * G₂) (derivative G₂)) := by
  unfold DifferentialRelation
  simp only [wronskianBracket, inner_derivative_mul2, inner_derivative_add2, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem bidegreeAtMost.mono {A A' T T' : ℕ} {u : K[X][X]} (h : bidegreeAtMost A T u) (hA : A ≤ A') (hT : T ≤ T') :
    bidegreeAtMost A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem bidegreeAtMost.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : bidegreeAtMost A₁ T₁ u) (hWitness : bidegreeAtMost A₂ T₂ v) :
    bidegreeAtMost (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 hWitness.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (hWitness.2 _))⟩

private theorem bidegreeAtMost.add {A T : ℕ} {u v : K[X][X]} (hu : bidegreeAtMost A T u) (hWitness : bidegreeAtMost A T v) : bidegreeAtMost A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 hWitness.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (hWitness.2 i))⟩

private theorem bidegreeAtMost.neg2 {A T : ℕ} {u : K[X][X]} (hu : bidegreeAtMost A T u) : bidegreeAtMost A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem bidegreeAtMost.sub2 {A T : ℕ} {u v : K[X][X]} (hu : bidegreeAtMost A T u) (hWitness : bidegreeAtMost A T v) : bidegreeAtMost A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hWitness.neg2

theorem bidegreeAtMost.scalar_mul {A T : ℕ} {u : K[X][X]} (c : K) (hu : bidegreeAtMost A T u) : bidegreeAtMost A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem bidegreeAtMost.derivative2 {A T : ℕ} {u : K[X][X]} (hu : bidegreeAtMost A T u) : bidegreeAtMost (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem bidegreeAtMost.hTDep {A T : ℕ} {u : K[X][X]} (hu : bidegreeAtMost A T u) : bidegreeAtMost A T (hTDep u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [coeff_inner_derivative2, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [coeff_inner_derivative2]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem bidegree_of_weight_and_degree {a A n : ℕ} {u : K[X][X]} (hw : LaurentPoly a (n : ℕ) u) (hA : u.natDegree ≤ A) : bidegreeAtMost A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem derivative_ne_zero_of_monic {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem bounded_witnesses_of_factorization : boundedFactorizationWitnesses := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 hDegreeOneBound hDegreeTwoBound hN hNAux2 hwt
  have hDegreeSum : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨hGOneWidth, hGTwoWidth⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have hGOneBidegree : bidegreeAtMost G₁.natDegree (a * G₁.natDegree) G₁ := bidegree_of_weight_and_degree hGOneWidth le_rfl
  have hGTwoBidegree : bidegreeAtMost G₂.natDegree (a * G₂.natDegree) G₂ := bidegree_of_weight_and_degree hGTwoWidth le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, hDegreeSum]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero_of_monic (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) hNAux2)
  refine ⟨hg, ?_⟩
  have hDerivGTwoNeZero : derivative G₂ ≠ 0 := derivative_ne_zero_of_monic h2 hDegreeTwoBound (hcast _ hDegreeTwoBound (by omega))
  have bG : bidegreeAtMost N (a * N) G := by rw [hG, ← hDegreeSum, mul_add]; exact hGOneBidegree.mul hGTwoBidegree
  have hDerivGBidegree := bG.derivative2
  have hInnerDerivGBidegree := bG.hTDep
  have hDerivGOneBidegree := hGOneBidegree.derivative2
  have hDerivGTwoBidegree := hGTwoBidegree.derivative2
  have bu : bidegreeAtMost (N - 1) (a * N) (derivative G₁ * G₂) := (hDerivGOneBidegree.mul hGTwoBidegree).mono (by omega) (by omega)
  have hJacobianBidegree : bidegreeAtMost N (a * N) (derivative G₂ * hTDep G₁ - hTDep G₂ * derivative G₁) :=
    ((hDerivGTwoBidegree.mul hGOneBidegree.hTDep).mono (by omega) (by omega)).sub2 ((hGTwoBidegree.hTDep.mul hDerivGOneBidegree).mono (by omega) (by omega))
  have hDerivGOne : bidegreeAtMost (N + G₁.natDegree) (a * N + a * G₁.natDegree) (wronskianBracket G (derivative G₁)) :=
    ((hDerivGBidegree.mul hDerivGOneBidegree.hTDep).mono (by omega) (by omega)).sub2 ((hInnerDerivGBidegree.mul hDerivGOneBidegree.derivative2).mono (by omega) (by omega))
  have hDerivGTwo : bidegreeAtMost (N + G₂.natDegree) (a * N + a * G₂.natDegree) (wronskianBracket G (derivative G₂)) :=
    ((hDerivGBidegree.mul hDerivGTwoBidegree.hTDep).mono (by omega) (by omega)).sub2 ((hInnerDerivGBidegree.mul hDerivGTwoBidegree.derivative2).mono (by omega) (by omega))
  have hTwoMulAN : 2 * a * N = a * N + a * N := by ring
  have t1 : bidegreeAtMost (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * hTDep G₁ - hTDep G₂ * derivative G₁)) := ((hDerivGOneBidegree.mul hDerivGTwoBidegree).mul hJacobianBidegree).mono (by omega) (by omega)
  have t2 : bidegreeAtMost (2 * N) (2 * a * N) (derivative G₂ * wronskianBracket G (derivative G₁)) :=
    (hDerivGTwoBidegree.mul hDerivGOne).mono (by omega) (by omega)
  have hDerivProductBidegree : bidegreeAtMost (2 * N) (2 * a * N) (derivative G₁ * wronskianBracket G (derivative G₂)) :=
    (hDerivGOneBidegree.mul hDerivGTwo).mono (by omega) (by omega)
  have hNegDoubleBidegree : bidegreeAtMost (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * hTDep G₁ - hTDep G₂ * derivative G₁))) + derivative G₂ * wronskianBracket G (derivative G₁) -
        derivative G₁ * wronskianBracket G (derivative G₂)) := by
    have hDoubleBidegree := t1.add t1
    rw [← two_mul] at hDoubleBidegree
    exact (hDoubleBidegree.neg2.add t2).sub2 hDerivProductBidegree
  have hR := differential_relation_of_product G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, hDerivGTwoBidegree.neg2.mono (by omega) (by omega),
      (hGTwoBidegree.scalar_mul _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr hDerivGTwoNeZero)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, hNegDoubleBidegree, hR, Or.inr hex⟩

end CharP

section CharZero

theorem rigidity_of_absolute_irreducibility : absoluteIrreducibilityRigidity := by
  intro hk L _ _ N G hG2 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := hG2.map _
  have hMappedNatDegree : (G.map (mapRingHom ι)).natDegree = N := by rw [hG2.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero_of_monic hmb (by omega) (by rw [hMappedNatDegree]; exact_mod_cast (by omega : N ≠ 0))
  have hDerivativeDegreeLe : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [hMappedNatDegree])
  constructor
  · intro u w hu hR
    have hRb := differential_relation_map ι hR
    obtain ⟨scalar, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have hMapSubDerivZero : u.map (mapRingHom ι) - C (C scalar) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [hMappedNatDegree]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans hDerivativeDegreeLe))) (by omega)
    have hDerivativeCoeff : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, hG2.coeff_natDegree, one_mul]
    have hCoeffEq := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp hMapSubDerivZero)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, hDerivativeCoeff, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at hCoeffEq
    have hCastNNeZero : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have hScalarEqMap : scalar = ι c := by
      rw [map_div₀, hCoeffEq, map_natCast]
      exact (mul_div_cancel_right₀ scalar (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← hScalarEqMap, ← derivative_map]
      exact sub_eq_zero.mp hMapSubDerivZero
    refine ⟨?_, c, hu'⟩
    unfold DifferentialRelation at hR
    rw [hu', curve_derivation_scalar_mul] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left hG2.ne_zero
  · intro x y hy hxy
    have hMappedCombination : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination hMappedCombination⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [hMappedNatDegree]; exact lt_of_le_of_lt natDegree_map_le hy)
      have hyZero : y = 0 := hinj (by simpa using hy0)
      rw [hyZero, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right hG2.ne_zero, hyZero⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end ArithmeticCore.D
