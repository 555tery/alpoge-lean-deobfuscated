/- Reading edition
Combines algebraic size estimates, logarithmic Jacobian nonvanishing and valuation
transfer results to establish the kernel series expansion reduction.
-/

module
public import P.Arithmetic.L.LogJacobianRatioReductionStatements
public import P.Vojta.L.LogDerivativeDeterminantCoordinates
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
open NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7
  ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.AbcCriteria.Compatibility.ExpansionOfTensorValuationBound
open Fintype (card)

namespace KernelSeriesReductionOfRatios

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, PolynomialBoundProperties.polynomial_bound_mono h hb, he⟩

theorem contains_bounded_elements_antitone {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : RationalPoint2 K F} (h : e ≤ e')
    (hz : ContainsAlgebraicElementsOfSize e' y z) : ContainsAlgebraicElementsOfSize e y z :=
  fun f hf => hz f (alg_of_size_mono2 h hf)

theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 1 y 0 :=
  ⟨X none, X_ne_zero _, PolynomialBoundProperties.bounded_X _, by simp⟩

theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    PolynomialBoundProperties.bounded_add2 (PolynomialBoundProperties.bounded_X _) (PolynomialBoundProperties.bounded_c_of_nat_abs_le (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem alg_of_size_map_iff {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : AlgOfSize2 g (ι ∘ y) (ι x) ↔ AlgOfSize2 g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have hFun : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [hFun, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem is_algebraic_adjoin_of_alg_of_size11 {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : AlgOfSize2 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hHNeZero, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have hMapEq12 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact hHNeZero (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hMapEq12))

theorem exists_preimage_of_mem_gen_map {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have hMapEq12 : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [hMapEq12] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem mem_and_val_mul {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := val_coe z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← val_coe, ← val_coe]

theorem log_jacobian_ne_zero_of_dual {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (hDual : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : RationalPoint2 K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : logJacobianDet D t ≠ 0 ∧ z.val (logJacobianDet D t) ≠ 0 := by
  have hIndexJ : logJacobianDet D t = ∏ i, (t i)⁻¹ := by
    unfold logJacobianDet
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [hDual]
      · simp [hDual, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [hIndexJ]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have hWitness := mem_and_val_mul z hP hQ
  rw [h1, ← hIndexJ, h0, zero_mul, val_coe z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at hWitness
  exact one_ne_zero hWitness

end KernelSeriesReductionOfRatios

open KernelSeriesReductionOfRatios

theorem kernel_series_reduction_of_ratios : KernelSeriesReductionOfRatios := by
  classical
  intro hRRestrict hEval2 hJSpec12 hBA hPR _ hCMul hSubsetF G G' hLift2 hL hC hAB hWeightEq3
  have hG : Good G := hLift2.1
  have hIndexJ : LogJacobianSizeBound G^[4] := hJSpec12 G hG hL
  have hIteratedEstimate : BoundedRatioTupleExists G^[12] G := hBA hSubsetF G hG hL hC hIndexJ
  have hPl : RatioAbsoluteValueTransfer G^[12] G := hPR G hG hL hC hWeightEq3 (hEval2 hCMul G (hRRestrict G hAB)) hIndexJ
  have hL' := hL
  unfold Size2.BoxEstimates at hL'
  obtain ⟨hMAux8, -, -, -, -, -, -, hDSpec, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hgLe : g ≤ G g := hG.le_growth_iterate 1 g
  let E : IndependentParameterField := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have hTauCard : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have product_le_saturatedFamily : E.StructuralData g c := by
    refine ⟨hTauCard, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (alg_of_size_map_iff _ hinj).2 (hX.size.1 j)
    · exact (alg_of_size_map_iff _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, AlgOfSize2 g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact alg_of_size_mono2 (by omega) (alg_of_size_zero _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact alg_of_size_mono2 h2 (alg_of_size_one _)
      · exact alg_of_size_mono2 (by omega) (alg_of_size_zero _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, AlgOfSize2 g E.y (τ₀ i) := fun i => (alg_of_size_map_iff _ hinj).2 (hX.size.2.2 i)
  have hTauHalf : ∀ a, τ₀ a ∈ gen c ∧ AlgOfSize2 (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, alg_of_size_mono2 hgLe (hT a)⟩
  have hTauZeroNe : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have hDTauZero : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, hNcard2⟩ := hC E₀ (G g) (hTauCard.trans hgLe)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have hMemPhi2 : ∀ f, f ∈ Φ ↔ AlgOfSize2 (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := exists_preimage_of_mem_gen_map w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := hLift2.le (hG.factorial_le_growth le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => hLift2.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((hMemPhi2 f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | AlgOfSize2 (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := hNcard2
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact alg_of_size_mono2 (hG' (i := 1) (by norm_num)) ((hMemPhi2 f).1 hf).1
  intro F _ _ z hz x hx
  have hzAux16 : ContainsAlgebraicElementsOfSize (G^[12] g) E.y z := contains_bounded_elements_antitone (hG' (by norm_num)) hz
  have hAlgebraic15 : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (is_algebraic_adjoin_of_alg_of_size11 E.indep hx)
  have hv₀ : z.val (logJacobianDet 𝒯.D τ₀) ≠ 0 :=
    (log_jacobian_ne_zero_of_dual 𝒯.D τ₀ hDTauZero hTauZeroNe z fun i => ⟨hz _ (alg_of_size_mono2 (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (alg_of_size_mono2 (hG' (i := 1) (by norm_num)) (hMAux8 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have hKey2 : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ archimedeanFactor2 v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, hTransform10, hvTauAux, hLocal3⟩ := hIteratedEstimate E g X.s _ c 𝒯.D τ₀ product_le_saturatedFamily hs hD hTauHalf F z v hzAux16 hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b product_le_saturatedFamily hs hD hτ hTransform10 F z v hzAux16 hvTauAux (hLocal3 b) x hAlgebraic15 hx
    have hDTau := injective_of_log_deriv_det_ne_zero 𝒯.D τ hTransform10
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (hMemPhi2 _).2 ⟨(alg_of_size_map_iff _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact ne_zero_of_log_jacobian_det_ne_zero2 𝒯.D τ hTransform10 b (by rw [← h1, h0, map_zero])
    have hDerivGraded : ∀ a, E.StructuralData (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨hTauCard.trans hgLe, hTauCard.trans hgLe, fun i => alg_of_size_mono2 hgLe (hD a i)⟩
    have hPointwise : ∀ a b, logJacobianRatio 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', AlgOfSize2 (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact alg_of_size_mono2 hgLe hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, AlgOfSize2 (G g) E.y (𝒯.D a (E.y i)) := fun a i => alg_of_size_mono2 hgLe (hD a i)
        have h1 := (hIndexJ E (G g) X.s 𝒯.D (Function.update τ b x) (hTauCard.trans hgLe) (hs.trans hgLe) hD' hu).1
        have h2 := (hIndexJ E (G g) X.s 𝒯.D τ (hTauCard.trans hgLe) (hs.trans hgLe) hD' fun a => (hτ a).2).2
        have h3 := (hMAux8 E _ _ _ h1 h2).2.1
        refine hz _ (alg_of_size_mono2 ?_ (by rw [logJacobianRatio, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : AlgOfSize2 (G (G g)) E.y (𝒯.D a (τ b)) := hDSpec E (G g) (𝒯.D a) (τ b) (hDerivGraded a) (hτ b).2
        have h2 : AlgOfSize2 (G (G g)) E.y (τ b)⁻¹ := (hMAux8 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (hMAux8 E _ _ _ h1 h2).2.1
        refine hz _ (alg_of_size_mono2 ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have hMapPsi : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply hDTau
      rw [← hMapPsi b, ← hMapPsi b', h]
    let finalCost : Fin X.s → F := fun b => z.val (logJacobianRatio 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then finalCost b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [log_deriv_eq_sum_det_ratios 𝒯.D τ x hTransform10 a, val_sum_mul_of_mem z (fun b => logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (hPointwise a b).1) (fun b => (hPointwise a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, finalCost, hMapPsi b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then finalCost b' else 0) = finalCost b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, hMapPsi b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := hKey2 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, hnPos8, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have hvSpec : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnPos8
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.add_le_iterate 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have hEntropyLe6 : archimedeanFactor2 v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold archimedeanFactor2
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [hvSpec] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (hEntropyLe6.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := hKey2 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, hnPos8, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have hEntropyLe6 : archimedeanFactor2 v.1 (G^[12] g) = 1 := by simp [archimedeanFactor2, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hnPos8 hnle
      have hNLeMul : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right hNLeMul (v.1.nonneg _)
          _ ≤ 1 := hEntropyLe6 ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
