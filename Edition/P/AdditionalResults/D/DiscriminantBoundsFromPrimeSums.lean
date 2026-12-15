/- Reading edition
Combines logarithmic estimates for small primes and divisors with a bound for large
discriminant primes to derive the Legendre discriminant trichotomy.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.L.LegendreArithmeticReductionStatements
import P.AdditionalResults.L.LegendreHeightAndOrderDichotomy

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.ArithmeticReductions

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G NumberField IsDedekindDomain

theorem sum_log_primes_le_twice_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have h6 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem sum_log_le_log2 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem discriminant_trichotomy_of_prime_sum : DiscriminantFromPrimeSum := by
  intro hKey hNormSq hLAux hSplitData hAStep K _ _ W _ N T hProdCompat fr label hKLarge
  classical
  have hProdFst := hProdCompat.1
  have hM1 : 1 ≤ Core.towerBound4 label := Nat.one_le_pow _ _ (by omega)
  by_cases hNGe2 : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.towerBound4 label : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.towerBound4 label : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases hKey K W N T hProdCompat hNGe2 fr label hKLarge with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨auxField, hAuxSpec, hsub, -⟩ := hLAux K W N T hProdCompat fr
  have hK0 : fr.lambdaInSplittingField ≠ 0 := fun h => LegendreHeightReduction.lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lambdaInSplittingField ≠ 1 := fun h => LegendreHeightReduction.lambda_ne_one fr (congrArg Subtype.val h)
  obtain ⟨hSplit, S, hS, hRS⟩ := hSplitData (PrimeFieldClosure2 W) fr.lambdaInSplittingField hK0 hK1
  let ι : PrimeFieldClosure2 W →+* HasCompatibleGaloisLift fr T :=
    (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)).codRestrict (HasCompatibleGaloisLift fr T) (fun a => hsub a a.2)
  have hD := (hNormSq (PrimeFieldClosure2 W) fr.lambdaInSplittingField (HasCompatibleGaloisLift fr T) ι).2
  have hOneLeAdjoinDegree : 1 ≤ Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) := Module.finrank_pos
  have hAdjoinDegreeLe : Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) ≤ Module.finrank ℚ (PrimeFieldClosure2 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (ratAdjoin fr.lambdaInSplittingField).val.toLinearMap) Subtype.val_injective
  have hFinrankPos : (0 : ℝ) < (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have hLogNormSum : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := by
    rw [hRS]; field_simp
  generalize Core.towerBound4 label = M at *
  set P := (discr (ratAdjoin fr.lambdaInSplittingField)).natAbs.primeFactors with hPEq
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let splitPred : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (PrimeFieldClosure2 W)), (p : 𝓞 (PrimeFieldClosure2 W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (PrimeFieldClosure2 W) fr.lambdaInSplittingField = 1 ∧ v.valuation (PrimeFieldClosure2 W) (1 - fr.lambdaInSplittingField) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have hSumSplit := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) splitPred (fun p => Real.log p)
  have hSmallPrimes : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    sum_log_primes_le_twice_bound _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have hDivPrimes : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := sum_log_le_log2 ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have hBadPrimes : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter splitPred, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set badPrimes := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter splitPred with hPointInput2
    have hPrimes3 : ∀ p ∈ badPrimes, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ badPrimes, ∃ v ∈ S, (p : 𝓞 (PrimeFieldClosure2 W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, hWitness, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, hWitness⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 hPrimeSpec6 hPrimeBound5 using hch
    have hinj : ∀ x ∈ badPrimes.attach, ∀ y ∈ badPrimes.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := hPrimeBound5 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((hAStep (PrimeFieldClosure2 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (hPrimes3 x.1 x.2) (hPrimeBound5 x.1 x.2)).2 (y.1 : ℤ)
      have h6 : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast h6
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hPrimes3 x.1 x.2) (hPrimes3 y.1 y.2)).1 h7)
    calc ∑ p ∈ badPrimes, Real.log p = ∑ x ∈ badPrimes.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach badPrimes (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ badPrimes.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (hPrimes3 x.1 x.2).pos
          · exact ((hAStep (PrimeFieldClosure2 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (hPrimes3 x.1 x.2) (hPrimeBound5 x.1 x.2)).1
      _ = ∑ v ∈ badPrimes.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (PrimeFieldClosure2 W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hWitness
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hWitness
            exact hPrimeSpec6 x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hGoodPrimes := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ splitPred p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, hFilterProp⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, hNotSmall⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, hFilterProp, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v hWitness
    by_contra hcon
    exact hnb ⟨v, hWitness, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField +
      (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / label + (M : ℝ)) := by
    rw [hLogNormSum] at hBadPrimes
    linarith
  have hLogSumNonneg5 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have hOneLeFinrank : (1 : ℝ) ≤ (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) := by exact_mod_cast hOneLeAdjoinDegree
  have hFinrankLe : (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) ≤ (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) := by exact_mod_cast hAdjoinDegreeLe
  have hrd : normalizedLogDiscriminant (ratAdjoin fr.lambdaInSplittingField) ≤ (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold normalizedLogDiscriminant
    have hpos : (0 : ℝ) < (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) := by ring
    linarith
  calc normalizedLogDiscriminant (ratAdjoin fr.lambdaInSplittingField) ≤ (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right hFinrankLe hLogSumNonneg5
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig hFinrankPos.le



end CyclicIsogenyBounds.F.ArithmeticReductions

namespace CyclicIsogenyBounds.F

theorem discriminant_from_prime_sum : DiscriminantFromPrimeSum := ArithmeticReductions.discriminant_trichotomy_of_prime_sum

end CyclicIsogenyBounds.F
