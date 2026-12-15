/- Reading edition
Under the stated curve and remainder hypotheses and p > 12aN², replaces a tower
approximation by one satisfying three explicit weighted degree bounds.
-/

import P.ExplicitBounds.B.BivariateWeightedDegreeArithmetic

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

private theorem exists_coeff_mod_decomposition {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem weighted_degree_bound_pow {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : HasWeightedDegreeBound a n x) (k : ℕ) : HasWeightedDegreeBound a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using HasWeightedDegreeBound.const_X_pow_mul_X_pow (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem exists_bounded_tower_approximation {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : TowerCurveData p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs lhsPoly R R' : K[X][X]}
    (h : CongruenceRelations p G b c Δ q qs lhsPoly R R') (hR : HasRemainderWeightBounds p a N 0 R R') :
    ∃ q' hqPrimeData remainderPoly : K[X][X], CongruenceRelations p G b c Δ q' hqPrimeData remainderPoly R R' ∧
      HasWeightedDegreeBound a (homogenizationWeight p a N : ℕ) q' ∧
      HasWeightedDegreeBound a ((homogenizationWeight p a N : ℤ) - (a + 1) * p) hqPrimeData ∧
      HasWeightedDegreeBound a ((homogenizationWeight p a N : ℤ) - 2 * p) remainderPoly := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨hRLeft, hRRight⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have hOneLeA := hA.one_le
  have hN2 := hA.two_le
  have hGNeOne : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have hNatDegreeDeltaPow : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.hDeltaDeg2]
  have hDegreeDeltaPowNeZero : (Δ ^ p).natDegree ≠ 0 := by
    rw [hNatDegreeDeltaPow]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have hDeltaPowNeZero : Δ ^ p ≠ 0 := fun h => hDegreeDeltaPowNeZero (by rw [h, natDegree_zero])
  rw [← hNatDegreeDeltaPow] at hRLeft hRRight
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have hOneLeAInt : (1 : ℤ) ≤ a := by exact_mod_cast hOneLeA
  have hTwoLeNInt : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have hPANNonneg : (0 : ℤ) ≤ p * a * N := by positivity
  have hOneLeAMulPred : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have hWeightDerivativeG : HasWeightedDegreeBound a (a * N - a) (derivative G) := hA.hWeightG.derivative3
  have hWeightGAux : HasWeightedDegreeBound a (a * N - 1) (innerDerivative G) := hA.hWeightG.inner_derivative_weight_bound
  have hWeightDivDeltaPow : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → HasWeightedDegreeBound a n Y →
      HasWeightedDegreeBound a (n - (Δ ^ p).natDegree) x := fun n x Y hMulEqY hY =>
    (HasWeightedDegreeBound.const_mul_iff hDeltaPowNeZero).1 (by rw [sub_add_cancel, hMulEqY]; exact hY)
  have hWeightModMonic : ∀ {n : ℤ} {u : K[X][X]}, HasWeightedDegreeBound a n u → HasWeightedDegreeBound a n (u %ₘ G) := fun hu =>
    (HasWeightedDegreeBound.mod_by_monic_and_div_by_monic hG hA.natDegree_eq hA.hWeightG hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := exists_coeff_mod_decomposition ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have hWeightRho : HasWeightedDegreeBound a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ hDegreeDeltaPowNeZero
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG hGNeOne
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have hMkModMonic : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hGDvdDeltaSub, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have hMkEq := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, hMkModMonic] at e1 e2 hMkEq
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul hDeltaPowNeZero]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, hMkModMonic] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * hMkEq)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * hMkEq)
  have ht : C (Δ ^ p) * ((lhsPoly - innerDerivative G ^ p * m) %ₘ G) = (R' + innerDerivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (innerDerivative G) ^ p * hMkEq)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (lhsPoly - innerDerivative G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hMkModMonic]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hMkModMonic]
    linear_combination e2 - AdjoinRoot.mk G (innerDerivative G) ^ p * AdjoinRoot.mk G m * hD
  · have hRBound14 : HasWeightedDegreeBound a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hRLeft.mono (by linarith)
    refine (hWeightDivDeltaPow _ _ _ hq (hWeightModMonic (hRBound14.add (hA.hWeightC.mul hWeightRho)))).mono ?_
    unfold homogenizationWeight; push_cast; nlinarith
  · refine (hWeightDivDeltaPow _ _ _ hs (hWeightModMonic ((weighted_degree_bound_pow hWeightDerivativeG p).mul hWeightRho))).mono ?_
    unfold homogenizationWeight; push_cast; nlinarith
  · have hRBound14 : HasWeightedDegreeBound a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hRRight.mono (by nlinarith)
    refine (hWeightDivDeltaPow _ _ _ ht (hWeightModMonic (hRBound14.add ((weighted_degree_bound_pow hWeightGAux
        p).mul hWeightRho)))).mono ?_
    unfold homogenizationWeight; push_cast; nlinarith

end ArithBounds.Curves2
