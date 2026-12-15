/- Reading edition
Combines a local branch, pole space dimension bounds, a cubic relation criterion and
fraction representations to obtain a cubic presentation at a smooth rational point.
-/

module
public import P.Consequences.P.PositiveGenusPointCountingFramework
public import P.Consequences.C.CubicRelationsFromBoundedFractions

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting.QuotientClosure
open Polynomial IntermediateField ArithmeticResults.Curves2 ArithmeticResults.IntegralPointCounting
    ArithmeticResults.IntegralPointCounting.CubicModelReduction

namespace GenusOneCubicPresentation

theorem fraction_eval_map_rat {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (a b : ℚ) :
    (A.map (mapRingHom (algebraMap ℚ L))).evalEval (a : L) (b : L) / (B.map (algebraMap ℚ L)).eval (a : L) =
      algebraMap ℚ L (A.evalEval a b / B.eval a) := by
  rw [← eq_ratCast (algebraMap ℚ L) a, ← eq_ratCast (algebraMap ℚ L) b, evalEval_map_mapRingHom, eval_map, eval₂_at_apply,
    map_div₀]

theorem exists_pole_space_of_genus_one (poleSubmodule : SinglePoleDimensionBound) {K : Type} [Field K]
    [Algebra ℚ K] {P : ℚ[X][X]} {x y : K}
    {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic) (hm : importedIsModel P x y) (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) (hK : IsCurveFunctionField ℚ K) (hb : IsLaurentBranch ι x y x₀ y₀)
    (hg : genus2 ℚ K = 1) (j : ℕ) : ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, HasBoundedSinglePole ι j f := by
  obtain ⟨V, hV, hf⟩ := poleSubmodule K P x y x₀ y₀ ι hP hm h0 h1 hK hb j
  exact ⟨V, by omega, hf⟩

end GenusOneCubicPresentation

open GenusOneCubicPresentation in
theorem genusOneCubicPresentation_of_reductions (branch : LaurentBranchExistence) (poleSubmodule :
    SinglePoleDimensionBound) (genus_le_one_dichotomy : RationalOrCubicModel)
    (fraction : BoundedFractionRepresentation) (line : SimpleGeneratorImpliesGenusZero) : GenusOneCubicPresentation := by
  intro K _ _ P x y x₀ y₀ n J T hP hm hg hdeg h0 h1 hT
  obtain ⟨hK, ι, hb⟩ := branch K P x y x₀ y₀ hP hm h0 h1
  rcases genus_le_one_dichotomy K ι hK (exists_pole_space_of_genus_one poleSubmodule hP hm h0 h1 hK hb hg) with
    ⟨s, -, -, hs⟩ | ⟨u, v, c, hu, hWitness, hEvalNoneNeZero, hExpFactor, hc3, hcs, huv⟩
  · have := line K s hK hs
    omega
  have hu3 : HasBoundedSinglePole ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := fraction K P x y _ n hP hm hK hdeg (pole_cleared_mem_or_div_mem hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := fraction K P x y _ n hP hm hK hdeg (pole_cleared_mem_or_div_mem hb hWitness)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le hdeg.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have hPow27 : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with hBDef
  set A := A₁ * C B₂ with hADef
  set A' := A₂ * C B₁ with hAPrimeDef2
  have hfA : FractionBounds (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    fraction_bounds_mul_cubic_denominator hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have hFracBound : FractionBounds (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := fraction_bounds_mul_cubic_denominator (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [hADef, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, hBDef]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have hAPrimeEval : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [hAPrimeDef2, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, hBDef]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have hCReal : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (clearedCubicRelation A A' B c) = 0 := by
    have h := map_clearedCubicRelation _ hCReal hc3 hAx hAPrimeEval
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have hDivEq2 := modByMonic_eq_zero_of_model_vanishing hP hm hQ
  obtain ⟨e, he, hProdBound⟩ := exists_distinct_cubic_factorization hExpFactor hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℚ := (T.image Prod.fst).filter (fun r => B.eval r = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, fraction_bounds_map_rat hfA, fraction_bounds_map_rat hFracBound, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have hYPowMulLeQ : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have hBEstimate : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [hYPowMulLeQ, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ hBEstimate h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at hEvalNoneNeZero
    omega
  · calc E.card ≤ B.roots.toFinset.card := Finset.card_le_card fun r hr => by
          have hr' := (Finset.mem_filter.1 hr).2
          simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
  · intro z hz hNormLe6
    have hNotMem : B.eval z.1 ≠ 0 := fun h => hNormLe6 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← eq_ratCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 hNotMem
    · rw [fraction_eval_map_rat, fraction_eval_map_rat, ← hProdBound, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have hRealization : ∀ r : ℚ, evalEvalRingHom z.1 z.2 (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom z.1 z.2 (C B) = B.eval z.1 := by simp
      have hvAux7 : ∀ D : ℚ[X][X], evalEvalRingHom z.1 z.2 D =
          evalEvalRingHom z.1 z.2 (C B) * (D.evalEval z.1 z.2 / B.eval z.1) := fun D => by
        rw [hCB, coe_evalEvalRingHom, mul_div_cancel₀ _ hNotMem]
      have h := map_clearedCubicRelation _ hRealization hc3 (hvAux7 A) (hvAux7 A')
      rw [← modByMonic_add_div (clearedCubicRelation A A' B c) P, hDivEq2, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2.2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 hNotMem)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end ArithmeticResults.IntegralPointCounting.QuotientClosure
