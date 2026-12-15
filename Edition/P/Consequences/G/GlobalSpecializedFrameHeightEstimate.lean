/- Reading edition
Combines quantitative size hypotheses and the product formula to bound a specialized frame
expression using coordinate heights, coefficient heights, field degree, and discriminant.
-/

module
public import P.Consequences.F.FrameLogJacobianExpansions
public import P.Consequences.C.CoordinateBasisAndBoundedPairs
public import P.Consequences.F.FrameCoordinatesAndJacobianFactorization
public import P.Consequences.F.FrameDimensionFromSelectedCoordinates
public import P.Consequences.N.NonunitPlaceNormSumBound
public import P.Consequences.H.HeightOfBoundedAlgebraicSpecializations
public import P.Consequences.C.ChartRatioAlgebraicSizeBounds
public import P.Consequences.C.ComparisonOfPlaceLogJacobianSums
public import P.Consequences.S.SpecialisationOfPolynomialEvaluations
public import P.Consequences.U.UniformCoefficientAndPlaceEstimates
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
open NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem map_aeval2 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem algOfSize_map {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : AlgOfSize2 e w x) : AlgOfSize2 e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← map_aeval2, he, map_zero]

private theorem algOfSize_one_zero2 {τ R : Type} [CommRing R] (v : τ → R) : AlgOfSize2 1 v 0 :=
  ⟨X none, X_ne_zero _, (polynomial_bound_properties2 (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem algOfSize_aeval_of_bounded {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : Bounded2 e H) : AlgOfSize2 (e + 1) v (aeval v H) := by
  have hX : Bounded2 e (X none : MvPolynomial (Option τ) ℤ) :=
    (polynomial_bound_properties2 (Option τ) τ 1 e (X none) 0).1 he ((polynomial_bound_properties2 (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : Bounded2 e (-(rename some H)) :=
    (polynomial_bound_properties2 (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((polynomial_bound_properties2 τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (polynomial_bound_properties2 (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem quotOfSize_mono4 {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : QuotOfSize2 e w x) : QuotOfSize2 e' w x := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  exact ⟨a, b, (polynomial_bound_properties2 _ ℤ _ _ a a).1 h ha, (polynomial_bound_properties2 _ ℤ _ _ b b).1 h hb, hNonneg6, hab⟩

private theorem aeval_mem_and_val_aeval4 {K F σ : Type} [Field K] [Field F] (z : RationalPoint2 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      LocalDerivativeReduction.val_eq_phi_of_mem2 z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [LocalDerivativeReduction.mem_and_val_add z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [LocalDerivativeReduction.mem_and_val_mul z hp.1 (hx i), hp.2]⟩

private def specialisationComap {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : RationalPoint2 K F) : RationalPoint2 L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem comap_val2 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : RationalPoint2 K F) (x : L) :
    (specialisationComap φ z).val x = z.val (φ x) := by
  unfold RationalPoint2.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (specialisationComap φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (specialisationComap φ z).A from h), dif_neg h]

private theorem sum_log_places_eq_zero3 {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have hWitness : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have hProdAux9 : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have hSumEq18 : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have hProductSqBound := NumberField.prod_abs_eq_one hq
  rw [hProdAux9] at hProductSqBound
  have h := congrArg Real.log hProductSqBound
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hWitness v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [hSumEq18]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hWitness v) _).ne'

theorem specialized_frame_height_bound {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hT : QuantitativeInputs G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.GenericFrame o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.DataAndLawsOfSize g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, AlgOfSize2 (G^[20] g) (combinedParameters c U ξ T) (y f m)) (hInvSize : ∀ f, frameLogJacobian4 Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (hz : HasFiniteFieldModel (G' g) (combinedParameters c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    placeLogSum (fun f => z.val (frameLogJacobian4 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := LocalDerivativeReduction.rat_scalar_tower_of_char_zero (k := k) (K := K)
  have hG : Good G := hIndexJ.1
  have holdsAtLocal := growth_closure_properties_hold G hG
  have hLift2 : ∀ b, G^[99] b ≤ G' b := ((holdsAtLocal.2.2.2.2.2.2.2.2.2.2 0 G' hIndexJ).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := holdsAtLocal.2.2.2.1
  have hStep17 : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(holdsAtLocal.2.2.2.2.1 i b x y hx hy).1, (holdsAtLocal.2.2.2.2.1 i b x y hx hy).2.1⟩
  have hGrowthLe3 : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have hPowLe : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (holdsAtLocal.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (hLift2 b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : Size2.BoxEstimates G := hT.1
  have hind : AlgebraicIndependent ℚ (combinedParameters c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := Frames2.frame_size_eq_card_selected_coords hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have hTRpow : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply hInvSize f
    unfold frameLogJacobian4
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have hCAlg : ∀ j, AlgOfSize2 g (combinedParameters c U ξ T) (algebraMap k K (c j)) := orthogonalCore.alg_of_size_algebra_map_parameter hΦ
  have hDerivAlg3 : ∀ i l, AlgOfSize2 g (combinedParameters c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have hAtomCount2 : ∀ i, AlgOfSize2 (G^[27] g) (combinedParameters c U ξ T) (Frames2.combinedValues c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact orthogonalCore.alg_of_size_mono2 (hGrowthLe3 27 g) (hCAlg j)
    · exact orthogonalCore.alg_of_size_mono2 (hGrowthLe3 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact orthogonalCore.alg_of_size_mono2 (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (Frames2.Index2 γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (hStep17 20 g _ _ hY ((hng.trans (hGrowthLe3 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (hStep17 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (hGrowthLe3 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (hPowLe 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (hStep17 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (Frames2.Index2 γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [Frames2.Index2]
    omega
  obtain ⟨P, restrictTo, emb, e, u, σ, hEmbedding, hBControl, hDual, hRestriction, hHeightBound4, hquot, hframe, hJac⟩ :=
    Frames2.exists_jointly_surjective_system hL hG hn hind y hy0 hm hAtomCount2
  set g₀ := G (G^[27] g) with hg₀
  have hgZeroEq : g₀ = G^[28] g := hsucc 27 g
  have hGg0 : G g₀ = G^[29] g := by rw [hgZeroEq, hsucc]
  have hgZeroPos : 1 ≤ g₀ := hgZeroEq ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (hPowLe 28 g (by omega))
  have hGOne : G g₀ + 1 ≤ G^[30] g := hGg0 ▸ (hStep17 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (hPowLe 29 g (by omega)))).1
  have hExpansion : ∀ x, AlgOfSize2 (G^[30] g) (combinedParameters c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (orthogonalCore.alg_of_size_mono2 (hG' 30 (by omega) g) hx)
  have hvAux7 : ∀ a, combinedParameters c U ξ T a ∈ z.A := by
    intro a
    have h := algOfSize_aeval_of_bounded (combinedParameters c U ξ T) le_rfl ((polynomial_bound_properties2 (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (hExpansion _ (orthogonalCore.alg_of_size_mono2 ((by norm_num : 2 ≤ 10 ^ 9).trans (hPowLe 30 g (by omega))) h)).1
  have hCardY : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans hgZeroEq.ge)
  have hQuotientProp : ∀ f s, QuotOfSize2 g₀ P.x (u f s) := fun f s => quotOfSize_mono4 hgZeroPos (hquot f s)
  have hLogNormBound2 : ∀ f, P.logJacobian2 (u f) ≠ 0 := fun f h0 => hInvSize f (by rw [hJac f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, hFamilyBound14, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P restrictTo Y u hBControl hDual hCardY hQuotientProp hLogNormBound2
  have hEvalApply : ∀ x, (specialisationComap emb z).val x = z.val (emb x) := comap_val2 emb z
  have hFamilyMem4 : ∀ f ∈ 𝒢, f ∈ (specialisationComap emb z).A := by
    intro f hf
    have h1 := algOfSize_map emb (hFamilyBound14.2 f hf)
    have h2 : emb ∘ (P.x ∘ restrictTo) = combinedParameters c U ξ T ∘ e := funext hRestriction
    rw [h2] at h1
    have h3 := Frames2.algOfSize_comp_equiv2 e.symm h1
    have h4 : (combinedParameters c U ξ T ∘ e) ∘ e.symm = combinedParameters c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (hExpansion _ (orthogonalCore.alg_of_size_mono2 (hGg0 ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (specialisationComap emb z) hFamilyMem4 with hex | hsum
  · exfalso
    obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hex
    have hHPrimeNonneg : rename e H ≠ 0 := fun h => hHNonneg (rename_injective e e.injective (by rw [h, map_zero]))
    have hPolyBound10 : Bounded2 (G g₀) (rename e H) := (polynomial_bound_properties2 _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 hErrorBound e
    have hFun : (fun a => z.val (combinedParameters c U ξ T a)) ∘ e = fun i => (specialisationComap emb z).val (P.x (restrictTo i)) := by
      funext i
      simp only [Function.comp_apply, hEvalApply, hRestriction]
    have hZeroTerm : aeval (fun a => z.val (combinedParameters c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, hFun, hEstimate11]
    have hNonzero : aeval (combinedParameters c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply hHPrimeNonneg
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := algOfSize_aeval_of_bounded (combinedParameters c U ξ T) (hgZeroPos.trans (hGrowthLe3 1 g₀)) hPolyBound10
    have hd := hExpansion _ (orthogonalCore.alg_of_size_mono2 hGOne hsz')
    apply hd.2 hNonzero
    rw [(aeval_mem_and_val_aeval4 z _ hvAux7 _).2]
    exact hZeroTerm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : Lang2.ImplicitDerivativeHeightBound G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set unitMonomialSupport := ∏ j : U, algebraMap k K (c j) with hPc
  have hProductNe : δ * unitMonomialSupport ≠ 0 := by
    intro h0
    apply hInvSize (a v₀)
    rw [hJac, h0, zero_mul]
  have hOneLe31 : 1 ≤ g := by omega
  have hResult2 := hL.2.1 (orthogonalCore.combinedParameterField hΦ)
  have hMAux8 := hL.1 (orthogonalCore.combinedParameterField hΦ)
  have hDeltaAlg : AlgOfSize2 (G g) (combinedParameters c U ξ T) δ :=
    (hResult2 g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => hDerivAlg3 i _
  have hFactorAlg : AlgOfSize2 (G g) (combinedParameters c U ξ T) unitMonomialSupport := by
    have h : AlgOfSize2 (G g) (combinedParameters c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (hResult2 g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show AlgOfSize2 g (combinedParameters c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact hCAlg i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact orthogonalCore.alg_of_size_mono2 hOneLe31 (algOfSize_one_zero2 (combinedParameters c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := hGrowthLe3 20 g
    omega
  have hAlgSize : ∀ f, AlgOfSize2 (G^[24] g) (combinedParameters c U ξ T) (frameLogJacobian4 Φ (y f)) := by
    intro f
    have hentry : ∀ m t, AlgOfSize2 (G^[23] g) (combinedParameters c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have hFrameCond : (orthogonalCore.combinedParameterField hΦ).StructuralData (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((orthogonalCore.combinedParameterField hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show AlgOfSize2 (G^[20] g) (combinedParameters c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact orthogonalCore.alg_of_size_mono2 (hOneLe31.trans (hGrowthLe3 20 g)) (algOfSize_one_zero2 _)
        · exact orthogonalCore.alg_of_size_mono2 (hGrowthLe3 20 g) (hDerivAlg3 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (orthogonalCore.combinedParameterField hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) hFrameCond
        (hy f m)
      have hinv := (hMAux8 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (hMAux8 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact orthogonalCore.alg_of_size_mono2 (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have hDetAux4 := (hResult2 (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (hGrowthLe3 23 g)) fun m t => hentry m t
    rw [hsucc] at hDetAux4
    exact hDetAux4
  have hLogRatio : ∀ f, emb (P.logJacobian2 (u f)) = frameLogJacobian4 Φ (y f) * (δ * unitMonomialSupport)⁻¹ := fun f => by
    rw [hJac f, mul_comm (δ * unitMonomialSupport), mul_assoc, mul_inv_cancel₀ hProductNe, mul_one]
  have hBudgetPowEq : ∀ f, AlgOfSize2 (G^[25] g) (combinedParameters c U ξ T) (emb (P.logJacobian2 (u f))) := by
    intro f
    rw [hLogRatio f]
    have h1 := (hMAux8 (G g) δ unitMonomialSupport hDeltaAlg hFactorAlg).2.1
    have h2 := (hMAux8 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (hMAux8 (G^[24] g) _ _ (hAlgSize f) (orthogonalCore.alg_of_size_mono2 (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have hAlgSpecialise : ∀ i ≤ 30, ∀ x, AlgOfSize2 (G^[i] g) (combinedParameters c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => hExpansion x (orthogonalCore.alg_of_size_mono2 (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(hAlgSpecialise 20 (by omega) _ (hy f m)).1, (hAlgSpecialise 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (hAlgSpecialise 0 (by omega) _ (hCAlg j)).2 (hind.ne_zero (.inl j))
  have hDeltaAdjoin := hAlgSpecialise 1 (by omega) δ hDeltaAlg
  have hFactorSpec2 := hAlgSpecialise 1 (by omega) unitMonomialSupport hFactorAlg
  have hProduct : δ * unitMonomialSupport ∈ z.A := mul_mem hDeltaAdjoin.1 hFactorSpec2.1
  have hqPos2 : z.val (δ * unitMonomialSupport) ≠ 0 := by
    rw [LocalDerivativeReduction.mem_and_val_mul z hDeltaAdjoin.1 hFactorSpec2.1]
    exact mul_ne_zero (hDeltaAdjoin.2 (left_ne_zero_of_mul hProductNe)) (hFactorSpec2.2 (right_ne_zero_of_mul hProductNe))
  have hAAux6 : ∀ f, emb (P.logJacobian2 (u f)) ∈ z.A ∧ z.val (emb (P.logJacobian2 (u f))) ≠ 0 := fun f =>
    ⟨(hAlgSpecialise 25 (by omega) _ (hBudgetPowEq f)).1, (hAlgSpecialise 25 (by omega) _ (hBudgetPowEq f)).2
      fun h0 => hLogNormBound2 f (hEmbedding (h0.trans (map_zero emb).symm))⟩
  have hjValLeOne : ∀ f, z.val (frameLogJacobian4 Φ (y f)) =
      z.val (δ * unitMonomialSupport) * (specialisationComap emb z).val (P.logJacobian2 (u f)) := by
    intro f
    rw [hEvalApply, hJac f, LocalDerivativeReduction.mem_and_val_mul z hProduct (hAAux6 f).1]
  have hu' : ∀ f s, (specialisationComap emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [hEvalApply]
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have hNormAux := Frames2.finite_nonunit_places_and_norm_bound (fun j : U => z.val (algebraMap k K (c j))) hcU
  have hFinite26 : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * unitMonomialSupport)))).Finite :=
    (FinitePlace.hasFiniteMulSupport hqPos2).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := LocalDerivativeReduction.place_log_jacobian_sum_le_of_local
    (fun f => z.val (frameLogJacobian4 Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (specialisationComap emb z).val (P.logJacobian2 (u f))) (fun f s => (specialisationComap emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * unitMonomialSupport))))
    (fun w => Real.log (w (z.val (δ * unitMonomialSupport)))) hFinite26
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) hNormAux.1
    (fun v => by
      beta_reduce
      rw [hjValLeOne, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hqPos2).ne'
        (InfinitePlace.pos_iff.2 (by rw [hEvalApply]; exact (hAAux6 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [hjValLeOne, map_mul, Real.log_mul (FinitePlace.pos_iff.2 hqPos2).ne'
        (FinitePlace.pos_iff.2 (by rw [hEvalApply]; exact (hAAux6 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((specialisationComap emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [hEvalApply, hj] at hs⟩
           · exact hA ⟨m, by rwa [hEvalApply, hm] at hs⟩))
  have hProductSqBound := sum_log_places_eq_zero3 hqPos2
  have hHeightAuxBound : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have hHEstimate : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hSumSelf : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have hMainBound : placeLogSum (fun f => z.val (frameLogJacobian4 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      placeLogSum (fun f => (specialisationComap emb z).val (P.logJacobian2 (u f))) (fun f s => (specialisationComap emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := hNormAux.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * unitMonomialSupport))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * unitMonomialSupport))) = 0 := hProductSqBound
    refine h.trans ?_
    rw [add_assoc (placeLogSum (fun f => (specialisationComap emb z).val (P.logJacobian2 (u f)))
      (fun f s => (specialisationComap emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [hSumSelf] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (placeLogSum (fun f => (specialisationComap emb z).val (P.logJacobian2 (u f)))
      (fun f s => (specialisationComap emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have hXiBase : z.val (ξ o) = 1 := by
    rw [Φ.inChart.2.1]
    exact LocalDerivativeReduction.val_one2 z
  have hXiBound2 : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact hXiBase.symm
    rw [h]
    exact logHeight_comp_le _ _
  have hCombinedSum : ∑ a', logHeight₁ (z.val (combinedParameters c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => hXiBound2 t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hTRpow) hHeightAuxBound
    exact add_le_add hSumSelf h2
  have hPow20 : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := holdsAtLocal.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have hyMem : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := Frames2.logHeight_val_le_of_algOfSize hR hind hPow20 (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (Frames2.combinedValues c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Frames2.combinedValues, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => hXiBound2 l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => hyMem f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have hLogHLe : logHeight (fun i => (specialisationComap emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (specialisationComap emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => hEvalApply _
    rw [h]
    exact (hHeightBound4 F z).trans hW
  have hIteratePos : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (hPowLe 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (hStep17 20 g _ _ hY (hng.trans (hGrowthLe3 20 g))).2
  have hFirstBound4 : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (hStep17 21 g _ _ n1 le_rfl).2
  have sampleDegrees : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (hStep17 22 g _ _ hIteratePos hFirstBound4).1
  have hPeriod2 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (hStep17 23 g _ _ ((by omega : r + 1 ≤ g).trans (hGrowthLe3 23 g)) sampleDegrees).2
  have hg1 : g + 1 ≤ G^[24] g := (holdsAtLocal.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have hPeriod3 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (hStep17 24 g _ _ hPeriod2 hg1).2
  have hMonoLeft : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans hgZeroEq.ge
  have hSmall : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans hgZeroEq.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((hPowLe 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := hgZeroEq.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (hGrowthLe3 28 _)
    have finiteness_branch_of_auxiliary_results := (hStep17 28 _ _ _ c1 c2).1
    have slotLabels : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl finiteness_branch_of_auxiliary_results
      rw [hsucc] at h
      exact h
    have widthFactor : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (hGrowthLe3 30 _)
    have hPowerLower2 := (hStep17 30 _ _ _ widthFactor slotLabels).1
    have hLowerBound6 := (hStep17 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (hPowLe 31 _ (by omega))) hPowerLower2).2
    exact (hLowerBound6 : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have hLocal : 1 ≤ 1 + Real.log |(discr F : ℝ)| := LocalDerivativeReduction.one_le_one_add_log_abs_discr2 F
  have hdNonneg : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have hNBound : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have hgPos : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hgPos (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hgPos]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have hScaledLe7 := mul_le_mul_of_nonneg_left hLogHLe hα0
  have hExp : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 hHeightAuxBound
  have t2 := mul_le_mul_of_nonneg_right hα2 hHEstimate
  have hEstimate13 := mul_le_mul_of_nonneg_right hα3 hdNonneg
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have zilber_pink_of_orthogonal_to_both : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) hHEstimate
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have all_statements_of_orthogonal_to_both : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hDegreeLe : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right hdNonneg hLocal
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
