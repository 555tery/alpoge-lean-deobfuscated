/- Reading edition
Uses homogeneous scaling and bounds on logarithmic derivatives to place a ratio of
logarithmic Jacobians in a valuation subring under chart hypotheses.
-/

module
public import P.Arithmetic.A.AlgebraicClosureBaseChange
public import P.Arithmetic.L.LogJacobianChangeOfCoordinates
public import P.Arithmetic.V.ValuationCentersOnCharts

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds.HasBoundedGaussianWitness
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.RegularGaussianRankBound

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ}
    (h : AlgOfSize2 g y a) (hg : g ≤ g') : AlgOfSize2 g' y a := by
  obtain ⟨H, hH, ⟨h₁, h₂⟩, hz⟩ := h
  exact ⟨H, hH, ⟨h₁.trans hg, h₂.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aeval_smul_of_isHomogeneous11 {σ K : Type} [Field K] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : K) (x : σ → K) :
    aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hIndexWeightEq := hp (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : ∑ i ∈ s.support, s i = d := by
    rw [← hIndexWeightEq]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hd]
  ring

theorem aeval_chart_eq_inv_pow_mul (P : Pair) (b : Fin (P.M + 1)) (j : Fin P.r) :
    aeval (fun i => P.x i / P.x b) (P.g j) = (P.x b)⁻¹ ^ P.deg j * aeval P.x (P.g j) := by
  rw [← aeval_smul_of_isHomogeneous11 (P.homogeneous j)]
  simp only [div_eq_inv_mul]

theorem quotOfSize_ratio (P : Pair) {g : ℕ} (hg : 1 ≤ g) (i b : Fin (P.M + 1)) :
    QuotOfSize2 g P.x (P.x i / P.x b) := by
  have hX : ∀ l : Fin (P.M + 1), Bounded2 g (X l : MvPolynomial (Fin (P.M + 1)) ℤ) := fun l =>
    ⟨by simpa using hg, by simp [support_X, coeff_X, Nat.one_le_two_pow]⟩
  exact ⟨X i, X b, hX i, hX b, by simpa using P.x_ne b, by simp [mul_div_cancel₀ _ (P.x_ne b)]⟩

theorem quotOfSize_aeval_dehomogenized (P : Pair) {g : ℕ} (b : Fin (P.M + 1)) {j : Fin P.r}
    (hj : Bounded2 g (P.g j)) (hNonzero : aeval P.x (P.g j) ≠ 0) :
    QuotOfSize2 g P.x (aeval (fun i => P.x i / P.x b) (P.g j)) := by
  have hIndexWeightEq : P.deg j ≤ g := by
    rw [← (P.homogeneous j).totalDegree fun h => hNonzero (by simp [h])]
    exact hj.1
  refine ⟨P.g j, X b ^ P.deg j, hj, ⟨by simpa using hIndexWeightEq, ?_⟩,
    by simpa using pow_ne_zero _ (P.x_ne b), ?_⟩
  · simp [X_pow_eq_monomial, support_monomial, Nat.one_le_two_pow]
  · rw [aeval_chart_eq_inv_pow_mul, map_pow, aeval_X, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (P.x_ne b)), one_mul]

theorem log_jacobian_ratio_mem_of_deriv_bound {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G)
    (alg : AlgebraicDerivativeGrowthBound G) (unit : UnitLogDerivIntegral G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (O : ValuationSubring P.K)
    (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    (q : PrimeSpectrum (P.chart2 b))
    (hq : ∀ s : P.chart2 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1)
    (v : Fin P.n → P.K) (hWitness : P.logJacobian2 v ≠ 0)
    (hbound : ∀ i a, AlgOfSize2 (G (G (G g))) (P.x ∘ T) a → dualLogDerivation P v i a / a ∈ O)
    (w : Fin P.n → P.K) (hw : ∀ l, P.UnitOff2 b q (w l)) :
    P.logJacobian2 w / P.logJacobian2 v ∈ O := by
  classical
  let φ : P.K →ₐ[ℚ] AlgebraicClosure P.K := IsScalarTower.toAlgHom ℚ P.K (AlgebraicClosure P.K)
  obtain ⟨O', hOAux⟩ := exists_extension_valuationSubring O
  have hTB := transcendenceBasis_algClosure hP
  let E : IndependentParameterField := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, hTB.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  let E₀ : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  obtain ⟨j₀, hjZero⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hn : P.n ≤ g := by
    have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
    have := Fintype.card_le_of_injective T hinj
    simp only [Fintype.card_fin] at this
    omega
  have hg₁ : g ≤ G g := (hG.lowerTail g).le
  have hg₂ : G g ≤ G (G g) := hG.1 hg₁
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, hOAux]
    exact hQ q
  have hsize : ∀ a, QuotOfSize2 g P.x a → AlgOfSize2 (G g) E.y (algebraMap P.K _ a) := fun a ha =>
    (algOfSize_algebraMap_iff _ _ _).2 ((additionLawsExistIff.2.1 E₀ g (Fin (P.M + 1))).1 P.x a hP.2.2.1 ha)
  have product_le_saturatedFamily : E.StructuralData (G (G g)) (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (algOfSize_algebraMap_iff _ _ _).2 (alg_of_size_mono2 (hP.2.2.1 l) (hg₁.trans hg₂))
  let A : Set E.K := Set.range fun i => algebraMap P.K _ (P.x i / P.x b)
  let h₀ : P.K := aeval (fun i => P.x i / P.x b) (P.g j₀)
  have hA : ∀ c ∈ P.chart2 b, algebraMap P.K E.K c ∈ Algebra.adjoin ℚ A := by
    intro c hc
    have : Algebra.adjoin ℚ A = (P.chart2 b).map φ := by
      rw [Pair.chart2, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [this]
    exact Subalgebra.mem_map.2 ⟨c, hc, rfl⟩
  have hh₀ : h₀ ∈ P.chart2 b := by
    change aeval _ (P.g j₀) ∈ _
    induction P.g j₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p p' hp hp' => simp only [map_add]; exact add_mem hp hp'
    | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hAH : ∀ a ∈ insert (algebraMap P.K E.K h₀) A, AlgOfSize2 (G g) E.y a ∧ a ∈ O' := by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact ⟨hsize _ (quotOfSize_aeval_dehomogenized P b (hP.2.2.2 j₀) hjZero),
        (hOAux _).2 (mem_valuation_of_mem_chart P O b hQ hx hh₀)⟩
    · exact ⟨hsize _ (quotOfSize_ratio P (by omega) i b), (hOAux _).2 (hx i)⟩
  have hNonzero : algebraMap P.K E.K h₀ ≠ 0 := by
    rw [ne_eq, map_eq_zero, show h₀ = _ from aeval_chart_eq_inv_pow_mul P b j₀]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (P.x_ne b))) hjZero
  have key : ∀ l i, dualLogDerivation P v i (w l) / w l ∈ O := by
    intro l i
    obtain ⟨D, hD⟩ := exists_derivation_extension_algClosure (dualLogDerivation P v i)
    have hBoundG : DerivativeGrowthOnSizedElements E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G (G (G g))) := by
      intro a ha hs
      obtain ⟨a₀, rfl⟩ := exists_preimage_of_mem_gen P ha
      refine ⟨?_, fun h => h.elim⟩
      rw [hD, ← map_div₀, O'.valuation_le_one_iff, hOAux]
      exact hbound i a₀ ((algOfSize_algebraMap_iff _ _ _).1 hs)
    have hB₂ : DerivativeGrowthOnSizedElements E O' False D Set.univ (G (G g)) := fun a _ ha =>
      alg E O' (G (G g)) (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' product_le_saturatedFamily False D hBoundG a
        (isAlgebraic_algebraicClosure P a) ha
    obtain ⟨N, ⟨s, hs, hSwap⟩, ⟨s', hs', hGramEstimate2⟩⟩ := (hw l).2 j₀
    have hu := unit E O' (G g) A (algebraMap P.K E.K h₀) (algebraMap P.K E.K (w l))
      (algebraMap P.K E.K s) (algebraMap P.K E.K s') N D hQ' hTB
      (by simp only [E, Fintype.card_fin]; omega) hAH hNonzero
      (valuation_algebraMap_eq_one6 hOAux (hq s hs))
      (valuation_algebraMap_eq_one6 hOAux (hq s' hs')) ?_ hB₂
    · rwa [hD, ← map_div₀, hOAux] at hu
    · rintro a (rfl | rfl | rfl | rfl)
      · exact hA _ s.2
      · exact hA _ s'.2
      · rw [← map_pow, ← map_mul, ← map_mul]
        exact hA _ hSwap
      · rw [← map_inv₀, ← map_pow, ← map_mul, ← map_mul]
        exact hA _ hGramEstimate2
  rw [log_jacobian_eq_det_mul P v hWitness w, mul_div_assoc, div_self hWitness, mul_one]
  let B : Matrix (Fin P.n) (Fin P.n) O := Matrix.of fun l i => ⟨_, key l i⟩
  have hB : (Matrix.of fun l i => dualLogDerivation P v i (w l) / w l) = O.subtype.mapMatrix B := by
    ext l i
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end ArithmeticCore.EffectiveDerivationBounds.HasBoundedGaussianWitness
