/- Reading edition
Reduces open projective point finiteness from valuative pluriforms to finite integral
ratio images, establishing finiteness of normalized model points avoiding a homogeneous
hypersurface and transferring the result to imported projective varieties.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.D.DensityObstructionViaEmptyEquationSystem
import P.Arithmetic.P.PluriformBasisRepresentation
import P.Arithmetic.H.HomogenizationAndClearing
import P.Arithmetic.P.PolynomialRelationsAndFiniteFibres

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness

open EmptySystemReduction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem power_zero {p : ℕ} (m : ℕ) (τ : Fin p → K) : power2 k m τ 0 = 0 :=
  zero_smul _ _

theorem smul_power {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • power2 k m τ b = power2 k m τ (a * b) :=
  smul_smul _ _ _

theorem empty_system_valuatively_integral (Y : ImportedModel k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (emptyEquationSystem Y).IsValuativelyIntegral T y :=
  fun _ _ j => j.elim0

theorem is_point_of_mul_of_ne_zero (Y : ImportedModel k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : IsPointOf2 Y y) {c : F} (hc : c ≠ 0) : IsPointOf2 Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG hGCover => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [aeval_mul_of_homogeneous10 hG, hy.2 G e hG hGCover, mul_zero]

theorem model_point_of_variety_point {V : ImportedProjVariety k} (Y : ImportedModel k V.functionField2)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.FracField2) = V.coord2 (ι j) / V.coord2 (ι 0)) (hc : V.coord2 (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.IsPoint2 y) : IsPointOf2 Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH hHx => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have hXNotMem2 : X i ∉ V.ideal := fun hXNotMem2 => hi (by simpa using hy.2 _ hXNotMem2)
    obtain ⟨j, rfl⟩ := hsurj i hXNotMem2
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((aeval_model_eq_zero_iff_rename_mem V Y ι hx hc hH).1 hHx)

theorem finite_integral_open_points_of_forms (hFI : FiniteIntegralRatioImage) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : ImportedModel k K) (Δ : WeightedEquationSystem Y) {n m : ℕ} (hn : 0 < n) (hTrdeg7 : HasTrdeg2 k K n)
    (ω : Fin (n + 1) → PluriForm2 k K n m) (hind : IndependentRatios2 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.HasLocalRepresentation O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ IsPointOf2 Y r ∧ aeval r G ≠ 0 ∧ Δ.IsValuativelyIntegral T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := hTrdeg7
  obtain ⟨hOmega2, g, hg, hGenusLe⟩ := hind
  obtain ⟨f₀, hf₀⟩ := pluriform_eq_power_of_trans_basis hs m (ω 0)
  have hFNeZero : f₀ ≠ 0 := by
    rintro rfl
    exact hOmega2 (hf₀.trans (power_zero _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have hPowBound8 : ∀ i, ω i = power2 k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [hGenusLe, hf₀, smul_power]
      rfl
  have hFiberSum : Δ.HasIndependentRegularPowers m s f := by
    refine ⟨hn, ?_, fun i O hO => (hPowBound8 i) ▸ hreg i O hO⟩
    have h : (fun i => power2 k m s (f i)) = ω := funext fun i => (hPowBound8 i).symm
    rw [h]
    exact ⟨hOmega2, g, hg, hGenusLe⟩
  obtain ⟨Q, P, hQ, hP⟩ := exists_common_coordinate_denominator Y f
  have hNatDegEq : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q hSumLeHalf hqv using fun i => exists_homogenization_eval_eq (P i) (hNatDegEq i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨hSumLeHalf i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, normSqSum, hGPrime2, hGCover, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk hFiberSum hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero hFNeZero hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R hFactorNeZero4 hMapMem3 using fun j : Fin (Y.M + 1) => exists_polynomial_relation_of_trdeg hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have hDBound2 : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => exists_cleared_rational_composition ((R j).coeff l) (hDBound2 j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have hHeightEstimates : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have hRelLead : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have hRelZero : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [hHeightEstimates j K Y.x hP0, hgx, hMapMem3 j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [hRelLead j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (hFactorNeZero4 j)
  obtain ⟨frameIndex, hDerivativeSpec, hWitness16⟩ := exists_homogenization_eval_eq W le_rfl
  refine ⟨G * frameIndex, _, hGPrime2.mul hDerivativeSpec, by rw [map_mul, hWitness16 _ Y.x Y.x_zero]; exact mul_ne_zero hGCover hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => finite_root_tuples fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, hRLe13, hRankAux3⟩
  rw [map_mul, hWitness16 _ r hr0] at hRLe13
  have hRhoLeTheta := right_ne_zero_of_mul hRLe13
  simp only [W, map_mul, map_prod] at hRhoLeTheta
  have hrAux2 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul hRhoLeTheta
  have hRankAux : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hRhoLeTheta) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul hRLe13, hRankAux3, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ hrAux2
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply hRankAux j
    rw [hRelLead j F r hrAux2]
    exact mul_eq_zero_of_right _ h1
  · have h1 := aeval_eq_zero_of_is_point_of Y hr hr0 (hRelZero j)
    rw [hHeightEstimates j F r hrAux2] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hrAux2)

theorem finite_open_points_of_valuative_forms (hFI : FiniteIntegralRatioImage) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : ImportedModel k K) {n : ℕ} (hn : 0 < n) (hgt : HasValuativeForms k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ IsPointOf2 Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨hTrdeg7, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, hGCover, hfin⟩ := finite_integral_open_points_of_forms hFI hk Y (emptyEquationSystem Y) hn hTrdeg7 ω hind
    fun i O hO => regular_empty_system_of_regular_on Y O (hreg i O hO)
  exact ⟨G, e, hG, hGCover, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, empty_system_valuatively_integral Y ∅ r⟩⟩

end ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open PolynomialFibreFiniteness EmptySystemReduction

theorem ratio_finiteness_to_open_points_step : RatioFinitenessToOpenPointsStep := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := exists_model_of_nonzero_coords V
  have hc0 : V.coord2 (ι 0) ≠ 0 := (coord_eq_zero_iff V _).not.2 (hι 0)
  obtain ⟨G, e, hG, hGCover, hfin⟩ := finite_open_points_of_valuative_forms hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (aeval_model_eq_zero_iff_rename_mem V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact hGCover h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have hNonzero : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, hxW3⟩, rfl⟩
    obtain ⟨hy0, hYAlgOfSize⟩ := hNonzero x hxW3
    refine ⟨inv_mul_cancel₀ hy0, is_point_of_mul_of_ne_zero Y (model_point_of_variety_point Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [aeval_mul_of_homogeneous10 hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) hYAlgOfSize
  · rintro x ⟨hxV, hxW3⟩ x' ⟨hxV2, hXPrimeMem3⟩ hxx'
    have hy0 := (hNonzero x hxW3).1
    have hValNeZero := (hNonzero x' hXPrimeMem3).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have hFirst := hxV2.2 _ hi
      rw [aeval_X] at h1 hFirst
      rw [h1, hFirst, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end ArithmeticCore.ImportedLogarithmicSpecialAck
