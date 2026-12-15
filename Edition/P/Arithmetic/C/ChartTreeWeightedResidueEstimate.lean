/- Reading edition
Combines Witt chart differences, filtered inverses, divided differences, and affine
residue formulas to bound the filtration level of weighted residue sums along a chart
tree.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

private def polynomialFiltrationOfAxioms {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) (h : Monotone (polynomialLevel F) ∧ (1 : A[X]) ∈ polynomialLevel F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ polynomialLevel F m → H ∈ polynomialLevel F n →
        G * H ∈ polynomialLevel F (m + n)) : AlgebraFiltration k A[X] where
  level := polynomialLevel F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem linear_factor_product_flat_map {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    linearFactorProduct (l.flatMap f) = (l.map fun x => linearFactorProduct (f x)).prod := by
  induction l with
  | nil => simp [linearFactorProduct]
  | cons x l ih => simp_all [linearFactorProduct]

private theorem map_linear_factor_product {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (linearFactorProduct L).map f = linearFactorProduct (L.map f) := by
  simp [linearFactorProduct, Polynomial.map_list_prod, Function.comp_def]

private theorem sub_coeff_zero {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem chart_factor_ne_zero {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : chartFactor r T i j l ≠ 0 := by
  unfold chartFactor
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem residue_bound_of_chart_laws : chartLawsImplyResidueBound := by
  intro hCompatible7 _ hConstEq hComparison3 levelMap hRestriction3 hProdBound hPowBound8 hLevelClosure hsplit hIntegralAux9 hRecover p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ hUpperBound7 hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := levelMap k (Ω → k) F
  have hC := (hRestriction3 k (Ω → k) F).2.1
  let ValuationLowerBound2 := polynomialFiltrationOfAxioms F (levelMap k (Ω → k) F)
  have hMismatchMem : signedWittAddCorrection p (X - 1 : (Ω → k)[X]) 1 ∈ polynomialLevel F p := by
    have h := (hRestriction3 k (Ω → k) F).2.2.1 p _ ((hCompatible7 p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (hCompatible7 p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → GaussianRayAgreement Q T i j → HasRequiredQuadruples Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (wittChartPolynomial p (a j ω) - wittChartPolynomial p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, hGStep, hGEq8⟩ := hG T i j hch
    obtain ⟨hij, hiAux2, -, hBounds2, hout⟩ := hch
    let levelA : ι × ι × ι × ι → Ω → k := fun q ω => differenceRatio (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => levelA (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let bigQp : (Ω → k)[X] := ∏ l ∈ A'ᶜ, chartFactor levelA T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then levelA (j, i, l, l') else levelA (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have hMapEval2 : ∀ ω l, (chartFactor levelA T i j l).map (ev ω) =
        chartFactor (differenceRatio fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (hRecover ι).1 _ _ (ev ω) levelA T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (hBounds2 l (hA hl))
    have hQp : bigQp ∈ polynomialLevel F (2 * r) := by
      have h := (hComparison3 k (Ω → k)[X] ValuationLowerBound2).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (hRecover ι).2.2.2 k (Ω → k) F levelA T i j l (fun h => hQ _ (hBounds2 l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (hComparison3 k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then levelA (j, i, l, l') else levelA (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have hRoot5 : ∀ l ∈ A', ν l * bigQp.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (bigQp.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [hMapEval2, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (hRecover ι).2.1 k _ T i j l l' (hinj ω) hij hiAux2 (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := hProdBound k (Ω → k) F ι A' β ν bigQp r (2 * r) r (Finset.card_le_univ _)
      hQp hν hRoot5
    obtain ⟨V', hV', hDvd8⟩ := hPowBound8 p k (Ω → k) F P bigQp V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * normalizedSecondCoeff p (a j ω - a i ω)) + C ub * signedWittAddCorrection p (X - 1) 1
    have hW : W ∈ polynomialLevel F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ hUpperBound7) hMismatchMem)
    let InitialLabel : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have hLevelOne3 : ∀ b ∈ InitialLabel, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have hProductPow : linearFactorProduct InitialLabel = P ^ (p + 1) := by
      rw [linear_factor_product_flat_map, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [linearFactorProduct, List.map_replicate, List.prod_replicate]
    have hPQ : factorProduct2 levelA T i j = P * bigQp := by
      rw [factorProduct2, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have hDegree := hLevelClosure.1 k (Ω → k) F InitialLabel (G * W * V') _ hLevelOne3
      (hmul _ _ _ _ (hmul _ _ _ _ hGStep hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle hDegree using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := hIntegralAux9 k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have hOmegaEq8 := hGEq8 ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with hRhoDef
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with hRPrimeDef2
    have hEvalDifference : aeval (t ω) (wittChartPolynomial p (a j ω) - wittChartPolynomial p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (normalizedSecondCoeff p (a j ω - a i ω)) +
          aeval x (signedWittAddCorrection p (X - 1 : k[X]) 1)) := by
      have h := hConstEq p k (a i ω) (a j ω - a i ω) (by rwa [sub_coeff_zero])
      rw [add_sub_cancel, sub_coeff_zero, ← hRhoDef] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : factorProduct2 (differenceRatio fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * bigQp.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, factorProduct2, factorProduct2, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (hMapEval2 ω l).symm
    have hEvalMulNe : aeval x (P.map (ev ω)) * aeval x (bigQp.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [factorProduct2]
      exact Finset.prod_ne_zero_iff.2 fun l _ => chart_factor_ne_zero _ T i j l
    obtain ⟨hPNonzero, hNeZeroQ⟩ := mul_ne_zero_iff.1 hEvalMulNe
    have hBAux7 : ∀ c ∈ InitialLabel.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have hQRelation : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((bigQp ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (bigQp.eval (β l)) = 1 := congrFun (hRoot5 l hl) ω
      change ((bigQp ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have hProductDvd : linearFactorProduct (InitialLabel.map (ev ω)) ∣ 1 - V'.map (ev ω) * (bigQp ^ (p + 1)).map (ev ω) := by
      rw [← map_linear_factor_product, hProductPow, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ hDvd8
    have hSplitEval := hsplit k (K ω) R' x _ hR' (InitialLabel.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((bigQp ^ (p + 1)).map (ev ω)) hBAux7 hQRelation hProductDvd
    have hEvalMapCompat : dividedDifference InitialLabel (G * W * V') ω =
        dividedDifference (InitialLabel.map (ev ω)) ((G * W * V').map (ev ω)) :=
      hLevelClosure.2 _ _ (ev ω) InitialLabel _
    have hEvalEq30 : (signedWittAddCorrection p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = signedWittAddCorrection p (X - 1) 1 := by
      rw [← coe_mapRingHom, (hCompatible7 p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * normalizedSecondCoeff p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (signedWittAddCorrection p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, hEvalEq30, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have hRScale : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [hRPrimeDef2, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [hEvalMapCompat, Polynomial.map_mul, ← hSplitEval, ← hRScale]
    congr 1
    rw [hEvalDifference, Polynomial.map_mul, map_mul (aeval x), hWx, ← map_linear_factor_product, hProductPow,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← hOmegaEq8, hΛ,
      map_mul (aeval x)]
    simp only [map_mul, mul_pow]
    field_simp
    ring
  intro T i hT
  induction hT with
  | leaf i =>
    convert (F.level N).zero_mem using 1
    funext ω
    simp
  | @node T A' i j hA _ _ hch hap _ _ ih₁ ih₂ =>
    convert add_mem (add_mem ih₁ ih₂) (cross T A' i j hA hch hap) using 1
    funext ω
    simp only [Pi.add_apply, ← mul_add]
    rw [← Finset.sum_sdiff hA, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add, ← mul_add, ← map_add, sub_add_sub_cancel]

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
