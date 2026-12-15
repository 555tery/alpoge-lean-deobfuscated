/- Reading edition
Extracts integer-valued constant families from the abc conjecture and the triple-counting
hypothesis, then chains intermediate step lemmas into each counting corollary for every
positive exponent ε.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions
public import P.Consequences.D.DiscriminantLatticeCountReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

theorem abc_family_of_abc (h : ExplicitEstimateStatements) : ∃ K : ℕ → ℕ, ReciprocalNaturalInequalities K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem count_family_of_hypothesis (h : CoprimeRadicalCountBound) : ∃ C : ℕ → ℕ, CoprimeRadicalCountFamily C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem conductor_count_of_steps (h₁ : NormalizedAbcPairIdentities) (h₂ : IntegralRadicalFromPairIdentities)
    (h₃ : ScaledRadicalFromIntegralBound) (h₄ : PairSumFromHeightConductor) (h₅ : FiberBoundFromPairIdentities) (h₆ : DistinctPrimePowerBound)
    (h₇ : FixedPrimeProductCountReduction) (h₈ : LargeHeightFromFixedProductCounts) : ExplicitLargeHeightCountReduction :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem derived_count_of_steps (h : ExplicitLargeHeightCountReduction) (h₆ : DistinctPrimePowerBound)
    (h₉ : ZeroCoefficientFromPrimePowerBound) (h₁₀ : SmallCoefficientHeightCount) (h₁₁ : ConductorCountByHeightSplit) : ExplicitConductorCountReduction :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem jheight_count_of_steps (h : ExplicitLargeHeightCountReduction) (h' : ExplicitConductorCountReduction)
    (h₁₂ : JHeightByCoefficientHeight) (h₁₃ : JHeightCountFromCoefficientBounds) : ExplicitJHeightCountReduction :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem asymptotic_of_steps (h : ExplicitLargeHeightCountReduction) (h₁ : DiscriminantVolumeScaling)
    (h₂ : DiscriminantVolumeTailBound) (h₃ : VerticalSliceLatticeBound) (h₄ : SliceSumVolumeBound) (h₅ : TruncatedLatticeFiniteness)
    (h₆ : LatticeEstimateFromSlices) (h₇ : PrimitiveLatticeMoebiusFormula) (h₈ : MoebiusZetaTenTailBound)
    (h₉ : TruncatedAsymptoticReduction) (h₁₀ : DiscriminantTailFromLargeHeight) (h₁₁ : FullDiscriminantCountReduction) :
    ExplicitDiscriminantCountReduction :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem conductor_bound_of_abc2 (h : ExplicitLargeHeightCountReduction) : LargeHeightCountFromAbc := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := abc_family_of_abc hA
  obtain ⟨C, hC⟩ := count_family_of_hypothesis hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨largeHeightCountConstant K C n, fun X Z hX hDataZ S hS => (h K C hK hC n X Z hX hDataZ S hS).trans ?_⟩
  gcongr

theorem derived_bound_of_abc (h : ExplicitConductorCountReduction) : ConductorCountFromAbc := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := abc_family_of_abc hA
  obtain ⟨C, hC⟩ := count_family_of_hypothesis hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨augmentedCountingBound (largeHeightCountConstant K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem jheight_bound_of_abc (h : ExplicitJHeightCountReduction) : JHeightCountFromAbc := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := abc_family_of_abc hA
  obtain ⟨C, hC⟩ := count_family_of_hypothesis hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨jHeightCountConstant (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)) n,
    fun X Z hX hDataZ S hS => (h K C hK hC n X Z hX hDataZ S hS).trans ?_⟩
  gcongr

theorem asymptotic_of_abc (h : ExplicitDiscriminantCountReduction) : DiscriminantAsymptoticFromAbc := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := abc_family_of_abc hA
  obtain ⟨C, hC⟩ := count_family_of_hypothesis hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨discriminantErrorConstant (largeHeightCountConstant K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end ArithmeticResults.DiscriminantCounting
