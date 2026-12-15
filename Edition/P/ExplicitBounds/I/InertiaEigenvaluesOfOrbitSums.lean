/- Reading edition
Proves the eigenvalue identity for weighted permutation orbit sums and bounds their
normalized valuation below by 1/e under inertia, integrality, and nonvanishing
assumptions.
-/

import P.ExplicitBounds.G.GaloisLocalGlobalStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.IdealPrimes
open NumberField IsDedekindDomain

namespace OrbitSumEigenvalues

variable {L : Type} [Field L] [NumberField L]

theorem aut_coordinate_transform (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : γ (Construction6.coordinateTransform2 u y) =
    Construction6.coordinateTransform2 u (γ y) := by
  fin_cases u <;> simp [Construction6.coordinateTransform2]

omit [NumberField L] in
theorem basic_index_base_eq_sum {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d)
    (k : Fin d.factorial) :
    (Construction6.basicIndex π u i k).base_proof ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ j) i)) :=
          by
  simp [Construction6.OrbitIndex.base_proof, Construction6.basicIndex]

theorem perm_pow_factorial_eq_one {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h : orderOf π ∣ d.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using orderOf_dvd_card (G := Equiv.Perm (Fin d))
        (x := π)
  exact orderOf_dvd_iff_pow_eq_one.1 h

theorem basic_orbit_sum_eigenidentity {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : Construction6.FixesRootAndPermutesCoordinates ζ x
        γ π) :
    ζ ^ (k : ℕ) * γ ((Construction6.basicIndex π u i k).base_proof ζ x) = (Construction6.basicIndex π u i
        k).base_proof ζ x := by
  have key : ∀ j ∈ Finset.range d.factorial,
      ζ ^ (k : ℕ) * γ (ζ ^ (j * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ j) i))) =
        ζ ^ ((j + 1) * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ (j + 1)) i)) := by
    intro j _
    rw [map_mul, map_pow, hγ.1, aut_coordinate_transform, hγ.2, pow_succ', Equiv.Perm.mul_apply]
    ring
  have h1 := Finset.sum_range_succ'
      (fun j => ζ ^ (j * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ j) i)))
      d.factorial
  have h2 := Finset.sum_range_succ
      (fun j => ζ ^ (j * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ j) i)))
      d.factorial
  have hN : ζ ^ (d.factorial * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ d.factorial) i)) =
      ζ ^ (0 * (k : ℕ)) * Construction6.coordinateTransform2 u (x ((π ^ 0) i)) := by
    rw [perm_pow_factorial_eq_one, pow_mul, hζ.pow_eq_one]
    simp
  beta_reduce at h1 h2
  rw [hN] at h2
  rw [basic_index_base_eq_sum, map_sum, Finset.mul_sum, Finset.sum_congr rfl key]
  exact add_right_cancel (h1.symm.trans h2)

theorem valuation_le_one_of_pow_eq_one (w : Construction6.FinitePlace3 L) {ξ : L} {n : ℕ} (hn : 0 < n) (h
    : ξ ^ n = 1) :
    w.valuation L ξ ≤ 1 := by
  by_contra hc
  have hlt : 1 < w.valuation L ξ ^ n := one_lt_pow₀ (not_le.1 hc) hn.ne'
  rw [← map_pow, h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_nat_cast_eq_one_of_not_dvd {w : Construction6.FinitePlace3 L} {q n : ℕ} (hw : Construction6.LiesAbovePrime w
    q) (hn : ¬ q ∣ n) :
    w.valuation L (n : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hw.1).2 hn)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (Int.castRingHom (𝓞 L)), ← hab]
  simpa using add_mem (Ideal.mul_mem_left _ (a : 𝓞 L) hw.2) (Ideal.mul_mem_left _ (b : 𝓞 L) hmem)

theorem valuation_one_sub_root_of_unity_eq_one {w : Construction6.FinitePlace3 L} {q n : ℕ} (hw : Construction6.LiesAbovePrime w
    q) (hn : ¬ q ∣ n) {ξ : L}
    (hPowOne3 : ξ ^ n = 1) (hξ : ξ ≠ 1) : w.valuation L (1 - ξ) = 1 := by
  have hnPos : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero q)
  have hValXi := valuation_le_one_of_pow_eq_one w hnPos hPowOne3
  have hle : w.valuation L (1 - ξ) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by simp) hValXi)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hValLtOne5 : ∀ j : ℕ, w.valuation L (1 - ξ ^ j) < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have he : 1 - ξ ^ (j + 1) = (1 - ξ ^ j) + ξ ^ j * (1 - ξ) := by ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ih ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hValXi j)) hlt
  have hGeomSumZero : ∑ j ∈ Finset.range n, ξ ^ j = 0 := by
    rw [geom_sum_eq hξ, hPowOne3, sub_self, zero_div]
  have hsum : (n : L) = ∑ j ∈ Finset.range n, (1 - ξ ^ j) := by
    rw [Finset.sum_sub_distrib, hGeomSumZero]
    simp
  have hlt' : w.valuation L (n : L) < 1 := by
    rw [hsum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => hValLtOne5 j
  rw [valuation_nat_cast_eq_one_of_not_dvd hw hn] at hlt'
  exact lt_irrefl _ hlt'

theorem fixed_by_zpowers_of_fixed {γ h : L ≃ₐ[ℚ] L} {y : L} (hy : γ y = y)
    (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hmem : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := by
    rw [MulAction.mem_stabilizer_iff]
    exact hy
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hmem hh)

theorem order_pos_of_valuation_lt_one3 (w : Construction6.FinitePlace3 L) {y : L} (hy : y ≠ 0) (h : w.valuation L y <
    1) :
    0 < Construction6.negLogValuation w y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold Construction6.negLogValuation
  rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega

theorem basic_orbit_sum_order_lower_bound (hGalois4 : ExponentStages.invariantValuationIntegral) [IsGalois ℚ L] {d : ℕ} (ζ :
    L) (x : Fin d → L)
    (w : Construction6.FinitePlace3 L)
    (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) (e : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : Construction6.FixesRootAndPermutesCoordinates ζ x γ π) (hw :
        Construction6.LiesAbovePrime w q)
        (hdLtQ : d < q)
    (hgen : Construction6.GeneratesLocalSubgroup w γ) (hk : (k : ℕ) ≠ 0) (he : 0 < e)
    (hfix : ∀ j : ℕ, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i))
    (hValLe8 : ∀ j : ℕ, w.valuation L (Construction6.coordinateTransform2 u (x ((π ^ j) i))) ≤ 1)
    (hB0 : (Construction6.basicIndex π u i k).base_proof ζ x ≠ 0) :
    1 / (e : ℝ) ≤ Construction6.normalizedOrder w q ((Construction6.basicIndex π u i k).base_proof ζ x) := by
  set B := (Construction6.basicIndex π u i k).base_proof ζ x with hB
  have hE : ζ ^ (k : ℕ) * γ B = B := basic_orbit_sum_eigenidentity ζ x γ π u i k hζ hγ
  have hqNotDvdFact : ¬ q ∣ d.factorial := fun h =>
      absurd ((Nat.Prime.dvd_factorial hw.1).1 h) (not_le.2 hdLtQ)
  have hζ1 : w.valuation L ζ ≤ 1 := valuation_le_one_of_pow_eq_one w d.factorial_pos hζ.pow_eq_one
  have hB1 : w.valuation L B ≤ 1 := by
    rw [hB, basic_index_base_eq_sum]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hζ1 _) (hValLe8 j)
  have hξ : ζ ^ (k : ℕ) ≠ 1 := fun h =>
    hk (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) k.isLt)
  have hPowOne3 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuation_one_sub_root_of_unity_eq_one hw hqNotDvdFact hPowOne3 hξ
  have hlt : w.valuation L B < 1 := by
    have hMulBEq : (1 - ζ ^ (k : ℕ)) * B = ζ ^ (k : ℕ) * (γ B - B) := by linear_combination -hE
    have h := congrArg (w.valuation L) hMulBEq
    rw [map_mul, map_mul, hunit, one_mul] at h
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hζ1 _))
      (hgen.1 B hB1)
  have hPowFixZeta : (γ ^ e) ζ = ζ := fixed_by_zpowers_of_fixed hγ.1 (Subgroup.npow_mem_zpowers γ e)
  have hBe : (γ ^ e) B = B := by
    rw [hB, basic_index_base_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hPowFixZeta, aut_coordinate_transform, hfix j]
  have hValLtOne5 : ∀ n : ℕ, (ζ ^ (k : ℕ)) ^ n * (γ ^ n) B = B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg γ ih
      rw [map_mul, map_pow, map_pow, hγ.1] at h
      rw [show γ ^ (n + 1) = γ * γ ^ n from pow_succ' γ n, AlgEquiv.mul_apply]
      calc (ζ ^ (k : ℕ)) ^ (n + 1) * γ ((γ ^ n) B) =
            ζ ^ (k : ℕ) * ((ζ ^ (k : ℕ)) ^ n * γ ((γ ^ n) B)) := by
            ring
        _ = B := by rw [h, hE]
  have hce : (ζ ^ (k : ℕ)) ^ e = 1 := by
    have h0 : ((ζ ^ (k : ℕ)) ^ e - 1) * B = 0 := by
      have := hValLtOne5 e
      rw [hBe] at this
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hB0)
  have hFixBPow : γ (B ^ e) = B ^ e := by
    calc γ (B ^ e) = (ζ ^ (k : ℕ)) ^ e * (γ B) ^ e := by rw [hce, one_mul, map_pow]
      _ = B ^ e := by rw [← mul_pow, hE]
  obtain ⟨n, hn⟩ := hGalois4 L w q (B ^ e) hw fun h hh => fixed_by_zpowers_of_fixed hFixBPow (hgen.2 h hh)
  have hValBPow : Construction6.normalizedOrder w q (B ^ e) = e * Construction6.normalizedOrder w q B := by
    unfold Construction6.normalizedOrder Construction6.negLogValuation
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_neg, Int.cast_mul,
        Int.cast_natCast]
    ring
  have hValBPos : 0 < Construction6.normalizedOrder w q B := by
    have hqNeZero : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    have hValQLtOne : w.valuation L (q : L) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 L) L) q]
      exact (w.valuation_lt_one_iff_mem _).2 hw.2
    exact div_pos (Int.cast_pos.2 (order_pos_of_valuation_lt_one3 w hB0 hlt))
      (Int.cast_pos.2 (order_pos_of_valuation_lt_one3 w hqNeZero hValQLtOne))
  have hePos : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hnpos : (0 : ℝ) < n := by rw [← hn, hValBPow]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hnpos : 0 < n)
  rw [div_le_iff₀ hePos]
  linarith [hn, hValBPow]

end OrbitSumEigenvalues

open OrbitSumEigenvalues

theorem base_frobenius_eigen : Construction6.BaseFrobeniusEigen := by
  intro hGalois4 L _ _ _ d ζ x w q γ π u i k e hζ hγ
  exact ⟨basic_orbit_sum_eigenidentity ζ x γ π u i k hζ hγ, fun hw hdLtQ hgen hk he hfix hValLe8 hB0 =>
    basic_orbit_sum_order_lower_bound hGalois4 ζ x w q γ π u i k e hζ hγ hw hdLtQ hgen hk he hfix hValLe8 hB0⟩

end ArithBounds.ProjectiveEstimates.IdealPrimes
