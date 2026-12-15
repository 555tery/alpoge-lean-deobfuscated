/- Reading edition
Shows that quotients of bounded integer polynomials in size-controlled elements are
algebraic of controlled size. It then derives a bounded-degree polynomial relation with
nonvanishing leading coefficient for an algebraic element y.
-/

module
public import P.Consequences.R.RelationFromIndependentCoefficients
public import P.Vojta.P.PolynomialCoefficientNormEstimates
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private theorem lt_growth_function4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem alg_of_size_ratio_aux {G : ℕ → ℕ} (hG : Good G) (hPeriodBounds3 : Size2.QuotientClosure G)
    (E : IndependentParameterField) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, AlgOfSize2 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, QuotOfSize2 (Vojta.shiftedPowerTower m) W (a j)) (j : κ) :
    AlgOfSize2 (G (G (Vojta.shiftedPowerTower m))) E.y (a j) :=
  (hPeriodBounds3 E (G (Vojta.shiftedPowerTower m)) ι).1 W (a j) (fun l ↦ AlgOfSize2.mono (hG.1 (Vojta.le_shifted_power_tower m)) (hW l))
    (QuotOfSize2.mono (lt_growth_function4 hG _).le (ha j))

theorem alg_of_size_of_quot_of_size {G : ℕ → ℕ} (hGrowth9 : Good G) (hPeriodBounds3 : Size2.QuotientClosure G) (E : IndependentParameterField)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, AlgOfSize2 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, QuotOfSize2 (Vojta.shiftedPowerTower m) W (a j)) (j : κ) :
    AlgOfSize2 (Vojta.tripleGrowthOfTower G m) E.y (a j) :=
  AlgOfSize2.mono (hGrowth9.1 (lt_growth_function4 hGrowth9 _).le)
    (alg_of_size_ratio_aux hGrowth9 hPeriodBounds3 E W m hW a ha j)

theorem exists_bounded_polynomial_relation {G : ℕ → ℕ} (hGrowth9 : Good G) (hPeriodBounds3 : Size2.QuotientClosure G)
    (hIndependent12 : Size2.HasTranscendenceBound G) (E : IndependentParameterField) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, AlgOfSize2 (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ Vojta.shiftedPowerTower m) (a : κ → E.K)
    (ha : ∀ j, QuotOfSize2 (Vojta.shiftedPowerTower m) W (a j)) (y : E.K) (hySize2 : AlgOfSize2 (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ Vojta.tripleGrowthOfTower G m ∧
      (∀ j, Bounded2 (Vojta.tripleGrowthOfTower G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (Vojta.shiftedPowerTower m))
  have hf : Vojta.shiftedPowerTower m < G (Vojta.shiftedPowerTower m) := lt_growth_function4 hGrowth9 _
  have hf₂ : G (Vojta.shiftedPowerTower m) < g₂ := lt_growth_function4 hGrowth9 _
  have hProductBound3 : m ≤ g₂ := (Vojta.le_shifted_power_tower m).trans (hf.trans hf₂).le
  have hGAux2 : G m ≤ g₂ := (hGrowth9.1 (Vojta.le_shifted_power_tower m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have hAlgebraic20 : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have heInjective : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e heInjective
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e heInjective
  have hIndep2 : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have hOneLe : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 hAlgebraic20
  have hFrameCond : E.StructuralData g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans hProductBound3, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact AlgOfSize2.mono hGAux2 hySize2
      · obtain ⟨j, hj⟩ := hsub x.2
        change AlgOfSize2 g₂ E.y (x : E.K)
        rw [← hj]
        exact alg_of_size_ratio_aux hGrowth9 hPeriodBounds3 E W m hW a ha j
  obtain ⟨H, hH, hErrorBound, hEstimate11⟩ := hIndependent12 E g₂ (Option s) _ hFrameCond hOneLe
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    exists_relation_of_algebraicIndependent _ hIndep2 y H hH hEstimate11
  refine ⟨L, fun j ↦ rename e (A j), hL.trans hErrorBound.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact Bounded2.rename e (Bounded2.coeff_option_equiv_left hErrorBound j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
