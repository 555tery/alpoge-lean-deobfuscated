/- Reading edition
Combines modular function estimates with paired inertia matrices satisfying an
intertwining or scaling condition to bound the local order of ρ for primes p ≥ 1000.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
public import P.Consequences.G.GaloisEigenvaluesOfTorsionValuationsPart2
public import P.Consequences.U.UnipotentIntertwinerTriangularityPart3
public import P.Consequences.S.SmallTriangularMatrixCriterionPart3
public import P.Consequences.L.LargeWeightedSumRangeChoicePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem largePrimeDetBound_of_nonscalar
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations)
    (hScale : wpDifferenceUnits) (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits)
    (hJsubO : jRamificationOrder) (hIndexJ : latticeJEqJ) (hSubset2 : puiseuxRootBound) (hQLower : QExpansionPolynomialInJ)
    (hQProp : SymmetricFunctionsPolynomialInJ) (hQBound : TwoVariableQExpansionPolynomialInJ)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hDisc : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : CompatibleTorsionBasis F L W₁ p ι ζ)
    (P₂ : CompatibleTorsionBasis F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (hRhoPos : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -projectiveVanishingOrder v (jInv2 W₁) ∧ -projectiveVanishingOrder v (jInv2 W₁) < M)
    (h₂ : 0 < -projectiveVanishingOrder v (jInv2 W₂) ∧ -projectiveVanishingOrder v (jInv2 W₂) < M)
    (hMapCompat : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt2 w σ ∧
      RepresentsTorsionAction P₁.e σ M₁ ∧ RepresentsTorsionAction P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      IntertwinesOrScalesTracelessPart ψ M₁ M₂) :
    WeightedJOrderBound p A N ρ (algebraMap F L (jInv2 W₁)) (algebraMap F L (jInv2 W₂)) w
      (relativeRamificationIndex (F := F) w * squareRootThreshold p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := hMapCompat
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hN1Pos : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have hN2Pos2 : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have hN1Lt : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have hN2Lt : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have hN1Sq : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left hN1Lt two_ne_zero) hM
  have hN2Sq : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left hN2Lt two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have hnOneLtP : n₁ < p := by nlinarith
  have hnTwoLtP : n₂ < p := by nlinarith
  have he : 0 < relativeRamificationIndex (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := relativeRamificationIndex (F := F) w with heDef2
  obtain ⟨K, hK, hsum⟩ := exists_range_with_large_weighted_sum hp hN1Pos hN2Pos2 hN1Sq hN2Sq
  set Λ : ℝ := (projectiveVanishingOrder w (n : L) : ℝ) + N * (e * squareRootThreshold p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    hApproxOne2, hApproxTwo, hr, hDBound⟩ := compatible_torsion_bases_valuation_data hW8 hWBound hGAuxiliary2
        hWAux4 hScale hTranslate2 hHoms hGen4 hJsubO hIndexJ hSubset2 hQLower
      hQProp hQBound hΔ₁ hDisc hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv hvSix
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast hnOneLtP⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast hnTwoLtP⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [hApproxOne2]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have hNAux5 : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have hRankLe2 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨hAux2, hKey6⟩ := conjugated_intertwiner_upper_triangular (by omega) hg₁ hg₂ hε₁ hε₂ hApproxOne2 hApproxTwo
    (hNAux5 n₁ hN1Pos hnOneLtP) (hNAux5 n₂ hN2Pos2 hnTwoLtP) hRankLe2 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right hN2Pos2 (congrArg Prod.fst h)
  have hSetProp : ∀ z ∈ s, IsSmallModularWitness ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact triangular_matrix_spec_of_small (hdet' ▸ ht) hAux2 hKey6 (Finset.mem_Icc.1 hk).1 hN1Pos hN2Pos2
      (hK k hk).1 (hK k hk).2
  obtain ⟨zeta6, G, -, hcusp⟩ := hR.cusp_of_orders_11223 ψ' s hdet' hSetProp
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have hlOnePos : 0 < l₁ := by positivity
  have hlTwoPos : 0 < l₂ := by positivity
  have hx1Le : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, hNondeg3⟩ := balanced_binomial_truncation_bound ν κ hκ hlOnePos hlTwoPos hx1Le hx₂' zeta6 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → cyclotomicIntegers p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (zeta6 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have hTruncEq : cyclotomicSquareTruncation κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * cyclotomicSquareTruncation κ g x₁ x₂ D := by
    unfold cyclotomicSquareTruncation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have hnBound : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have hRhoLe8 : ν (algebraMap L Ω (n : L)) = ((projectiveVanishingOrder w (n : L) : ℝ) : WithTop ℝ) := hν _ hnBound
  have hT : (((projectiveVanishingOrder w (n : L) : ℝ) + N * (e * squareRootThreshold p) : ℝ) : WithTop ℝ) ≤
      ν (cyclotomicSquareTruncation κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [hTruncEq, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), hRhoLe8, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (hNondeg3 D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have heBound2 : (0 : ℝ) ≤ e := by positivity
    unfold squareRootThreshold
    have := mul_le_mul_of_nonneg_left hsum heBound2
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      cyclotomicSquareTruncation κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (cyclotomicSquareTruncation κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have hLowerBound23 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (hDBound D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, hRhoLe8, hν ρ hRhoPos, hx1Le, hx₂'] at hLowerBound23
  have key : Λ ≤ (projectiveVanishingOrder w (n : L) : ℝ) + projectiveVanishingOrder w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at hLowerBound23
    exact hLowerBound23
  unfold WeightedJOrderBound weightedNegativeJOrders
  rw [vanishing_order_algebraMap_eq_mul_ramification hwv, vanishing_order_algebraMap_eq_mul_ramification hwv]
  have hv₁ : projectiveVanishingOrder v (jInv2 W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : projectiveVanishingOrder v (jInv2 W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, hN1Pos])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, hN2Pos2])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end ArithmeticResults
