/- Reading edition
Proves that integrality and algebraicity over a subalgebra transfer to any subalgebra over
which its generators are integral. Uses this to derive the logarithmic derivative
integrality criterion from a pole statement.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.D.DifferentialIntegralityUnderAdjunction

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights

namespace IntegralityTransfer3

theorem isIntegral_of_subset {K A A' : Type} [Field K] [CommRing A] [CommRing A'] [Algebra A K] [Algebra A' K]
    {S₁ : Subalgebra A K} {S₂ : Subalgebra A' K} (h : ∀ x ∈ S₁, x ∈ S₂) {y : K} (hy : IsIntegral S₁ y) :
    IsIntegral S₂ y := by
  obtain ⟨p, hp, hpy⟩ := hy
  let f : S₁ →+* S₂ :=
    { toFun := fun x => ⟨x, h x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨p.map f, hp.map f, ?_⟩
  have hf : (algebraMap S₂ K).comp f = algebraMap S₁ K := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hf]
  exact hpy

theorem isIntegral_trans_of_integral_gens {K A A' : Type} [Field K] [CommRing A] [CommRing A'] [Algebra A K]
    [Algebra A' K] {S : Subalgebra A K} {R : Subalgebra A' K} (hR : ∀ r ∈ R, IsIntegral S r) {y : K}
    (hy : IsIntegral R y) : IsIntegral S y := by
  have hC : IsIntegral (integralClosure S K) y :=
    isIntegral_of_subset (S₂ := integralClosure S K) (fun r hr => hR r hr) hy
  exact isIntegral_trans (R := S) y hC

theorem isAlgebraic_trans_of_integral_gens {K A A' : Type} [Field K] [CommRing A] [CommRing A'] [Algebra A K]
    [Algebra A' K] {S : Subalgebra A K} {R : Subalgebra A' K} (hR : ∀ r ∈ R, IsIntegral S r) {z : K}
    (hz : IsAlgebraic R z) : IsAlgebraic S z := by
  obtain ⟨y, hy0, hy⟩ := hz.exists_integral_multiple
  have hValNeZero : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have h1 : IsAlgebraic S ((y : K) * z) := by
    rw [Algebra.smul_def] at hy
    exact (isIntegral_trans_of_integral_gens hR hy).isAlgebraic
  have h2 : IsAlgebraic S (y : K)⁻¹ := IsAlgebraic.inv_iff.mpr (hR y y.2).isAlgebraic
  have h3 := h1.mul h2
  rwa [mul_comm (y : K) z, mul_assoc, mul_inv_cancel₀ hValNeZero, mul_one] at h3

end IntegralityTransfer3

open IntegralityTransfer3 in
theorem pole_to_criterion : PoleToCriterion := by
  intro pole place K _ _ R D H x N hfin hRData hDAux8 hEntropyBound2 hHNonneg hDProp _ hHN
  classical
  by_contra hρ
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).mp hRData
  obtain ⟨s, φ, hPhiInj, hIntAux4⟩ := exists_integral_inj_algHom_of_fg ℚ R
  let T : Fin s → K := fun i => (φ (X i) : K)
  have hTR : ∀ i, T i ∈ R := fun i => (φ (X i)).2
  have hAeval : (aeval T : MvPolynomial (Fin s) ℚ →ₐ[ℚ] K) = R.val.comp φ :=
    algHom_ext fun i => by simp [T]
  let S : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range T)
  let ψ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] S := aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hψ : S.val.comp ψ = R.val.comp φ := algHom_ext fun i => by simp [ψ, T]
  have hψ' : (algebraMap S K).comp (ψ : MvPolynomial (Fin s) ℚ →+* S) =
      (R.val : R →+* K).comp (φ : MvPolynomial (Fin s) ℚ →+* R) := congrArg AlgHom.toRingHom hψ
  have hint : ∀ y ∈ R, IsIntegral S y := by
    intro y hy
    obtain ⟨p, hpPow, hp⟩ := hIntAux4 ⟨y, hy⟩
    refine ⟨p.map (ψ : MvPolynomial (Fin s) ℚ →+* S), hpPow.map _, ?_⟩
    rw [Polynomial.eval₂_map, hψ']
    have h := Polynomial.hom_eval₂ p (φ : MvPolynomial (Fin s) ℚ →+* R) (R.val : R →+* K) ⟨y, hy⟩
    rw [show Polynomial.eval₂ (φ : MvPolynomial (Fin s) ℚ →+* R) ⟨y, hy⟩ p = 0 from hp, map_zero] at h
    exact h.symm
  let κ : IntermediateField ℚ K := ⊥
  have hκ : ∀ c : κ, ∃ r : ℚ, algebraMap ℚ K r = c := fun c => IntermediateField.mem_bot.mp c.2
  have hsurj : Function.Surjective (algebraMap ℚ κ) := fun c => by
    obtain ⟨r, hr⟩ := hκ c
    exact ⟨r, Subtype.ext hr⟩
  have hMapEq12 : ∀ p : MvPolynomial (Fin s) κ, ∃ p₀ : MvPolynomial (Fin s) ℚ, p = map (algebraMap ℚ κ) p₀ ∧
      aeval T p = R.val (φ p₀) := fun p => by
    obtain ⟨p₀, rfl⟩ := MvPolynomial.map_surjective _ hsurj p
    refine ⟨p₀, rfl, ?_⟩
    rw [MvPolynomial.aeval_map_algebraMap, hAeval]
    rfl
  let adjoinT : Subalgebra κ K := Algebra.adjoin κ (Set.range T)
  have hSubsetR : ∀ y ∈ adjoinT, y ∈ R := by
    intro y hy
    change y ∈ Algebra.adjoin κ (Set.range T) at hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨p₀, -, hp₀⟩ := hMapEq12 p
    change aeval T p ∈ R
    rw [hp₀]
    exact (φ p₀).2
  have hSubsetFromS : ∀ y ∈ S, y ∈ adjoinT := by
    intro y hy
    change y ∈ Algebra.adjoin ℚ (Set.range T) at hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p₀, rfl⟩ := hy
    change aeval T p₀ ∈ Algebra.adjoin κ (Set.range T)
    rw [← MvPolynomial.aeval_map_algebraMap κ, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  have hind : AlgebraicIndependent κ T := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨p₀, rfl, hp₀⟩ := hMapEq12 p
    have h0 : φ p₀ = 0 := Subtype.ext (hp₀.symm.trans hp)
    rw [hPhiInj (h0.trans (map_zero φ).symm), map_zero]
  have hT : IsTranscendenceBasis κ T := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨fun z => isAlgebraic_trans_of_integral_gens
      (fun r hr => isIntegral_of_subset hSubsetFromS (hint r hr)) (hfin.2 z)⟩
  have hfg : (⊤ : IntermediateField κ K).FG := by
    obtain ⟨t, ht⟩ := hfin.1
    refine ⟨t, eq_top_iff.mpr fun z _ => ?_⟩
    have hle : IntermediateField.adjoin ℚ (t : Set K) ≤
        (IntermediateField.adjoin κ (t : Set K)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin κ _)
    exact hle (ht ▸ IntermediateField.mem_top)
  have hRhoLeT : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) (D x / x) := fun h =>
    hρ (isIntegral_of_subset hSubsetR h)
  obtain ⟨q, v, R', B, e, hq, hvRho, -, hR', hB, hBe, hBMem, hunit⟩ := pole K κ hfg s T hT _ hRhoLeT
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have hNonDivNe : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have hEval14 : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R' := fun p =>
    (hR' _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have hInvAux4 : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R' := fun b hb =>
    (hR' _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (hNonDivNe b hb)]⟩
  have hRRestrict : R' ≤ B := fun r hr => (hB r).mpr (isIntegral_algebraMap (R := R') (A := K) (x := ⟨r, hr⟩))
  have hvAux3 : ∀ r ∈ R', v r ≤ 1 := fun r hr => hBMem r (hRRestrict hr)
  have hSubsetRPrime : ∀ y ∈ adjoinT, y ∈ R' := by
    intro y hy
    change y ∈ Algebra.adjoin κ (Set.range T) at hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact hEval14 p
  have hIB : ∀ y, IsIntegral R y → v y ≤ 1 := fun y hy => hBMem y ((hB y).mpr
    (isIntegral_trans_of_integral_gens (fun r hr => isIntegral_of_subset (fun z hz => hSubsetRPrime z (hSubsetFromS z hz))
      (hint r hr)) hy))
  have hValLeOne9 : ∀ r ∈ R, v r ≤ 1 := fun r hr => hIB r (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  have hDeriv10 : ∀ p : MvPolynomial (Fin s) κ, v (D (aeval T p)) ≤ 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨r, hr⟩ := hκ a
      rw [aeval_C, show algebraMap κ K a = algebraMap ℚ K r from hr.symm, D.map_algebraMap, map_zero]
      exact zero_le
    | add p p' hp hp' =>
      rw [map_add, map_add]
      exact v.map_add_le hp hp'
    | mul_X p j hp =>
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        exact mul_le_one' (hvAux3 _ (hEval14 p)) (hIB _ (hDAux8 _ (hTR j)))
      · rw [map_mul]
        exact mul_le_one' (hValLeOne9 _ (hTR j)) hp
  have hdR : ∀ r ∈ R', v (D r) ≤ 1 := by
    intro r hr
    obtain ⟨a, b, hb, hab⟩ := (hR' r).mp hr
    have h1 := congrArg (fun y => D y) hab
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : D r = (D (aeval T a) - r * D (aeval T b)) * (aeval T b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hNonDivNe b hb)]
      linear_combination h1
    rw [h2, map_mul]
    refine mul_le_one' ((v.map_sub _ _).trans (max_le (hDeriv10 a) ?_)) (hvAux3 _ (hInvAux4 b hb))
    rw [map_mul]
    exact mul_le_one' (hvAux3 r hr) (hDeriv10 b)
  have hBBound2 : ∃ M, ∀ b ∈ B, v (D b) ≤ M := by
    refine ⟨max 1 (e.sup fun y => v (D y)), fun b hb => ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
    · intro y hy
      exact le_max_of_le_right (Finset.le_sup (f := fun y => v (D y)) (Finset.mem_coe.mp hy))
    · simp
    · intro y z _ _ hy hz
      rw [map_add]
      exact v.map_add_le hy hz
    · intro r y hy ih
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc v (algebraMap R' K r) * v (D y) ≤ 1 * max 1 (e.sup fun y => v (D y)) :=
              mul_le_mul' (hvAux3 _ r.2) ih
          _ = _ := one_mul _
      · rw [map_mul]
        exact (mul_le_one' (hBMem y ((hBe y).mpr hy)) (hdR _ r.2)).trans (le_max_left _ _)
  have hInitial3 : v H < 1 := by
    by_contra h
    have h1 : v H = 1 := le_antisymm (hValLeOne9 H hEntropyBound2) (not_lt.mp h)
    have h2 := hIB _ hHN
    rw [map_mul, map_pow, h1, one_pow, one_mul] at h2
    exact absurd hvRho (not_lt.mpr h2)
  exact absurd hvRho (not_lt.mpr (place K v R' B hRRestrict hBMem (fun b hb => (hB b).mp hb) hunit D hdR hBBound2 H hHNonneg hInitial3
    (hIB _ hDProp) x))

end ArithmeticCore.EffectiveDerivationBounds
