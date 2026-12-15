/- Reading edition
Combines approximation and height estimates with scaling invariance and vanishing boundary
count to bound a sum of local proximity terms when every chart has empty boundary.
-/

module
public import P.Consequences.V.ValuationWitnessFromDifferentialData
public import P.Consequences.D.DifferentialBasisGeneratorConstruction
public import P.Consequences.S.SpecialisedQuotientHeightBound
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace EmptyBoundaryProximityReduction

theorem proximity_sum_smul {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    placeLogHeightRatioSum e (c • x) (fun i => c ^ e * t i) V = placeLogHeightRatioSum e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold placeLogHeightRatioSum
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem boundary_count_eq_zero_of_empty {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : importedLogForms ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.boundaryCount2 z = 0 := by
  unfold importedLogForms.boundaryCount2
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro hWitness
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := hWitness o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem map_aeval3 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem val_aeval {K F τ : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, map_aeval3]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [ArithmeticCore.V.RationalPoint2.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, map_aeval3]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [ArithmeticCore.V.RationalPoint2.val, dif_pos (ht i)])

theorem proximity_growth_bounds {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := hIndexJ.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, hIterate, hsum, -⟩ := growth_closure_properties_hold G hG
  obtain ⟨hlt', -, -, hIterMono, hsum', -, -, -, hTailGrowth, -⟩ := growth_closure_properties_hold G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.le_jump x).trans (hIndexJ.2 x)
  have hGLe12 : ∀ x, G' x ≤ G'' x := fun x => (hG'.le_jump x).trans (hJ'.2 x)
  have CanMatch : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have hShiftLe : d ≤ G^[30] M := (Nat.le_add_left d m).trans (hIterate 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ hIterate 5 30 m M (by norm_num) hmM
  have hLeMul3 : G^[4] m ≤ G^[30] M := hIterate 4 30 m M (by norm_num) hmM
  have hLeU : G^[30] M ≤ G^[31] M := hIterate 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 hLeMul3).2.1
  have p2 := (hsum 31 M _ _ p1 hLeU).2.1
  have s1 := (hsum 30 M _ _ hLeMul3 hShiftLe).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have hmLe5 : m ≤ G' g := (hIterate 0 50 m m (by norm_num) le_rfl).trans hm
  have hMulVecY : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (hmLe5.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((hIterMono 35 99 y y (by norm_num) le_rfl).trans (by simpa using hTailGrowth 1 (by norm_num) y)).trans (hJ'.2 y)
  have hGAux2 : G^[4] m ≤ G^[50] m := hIterate 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (hIterate 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((hIterate 5 50 m m (by norm_num) le_rfl).trans hm).trans (hGLe12 g)
  · refine tot.trans ((CanMatch 33 M).trans (((hIterMono 33 33 M _ le_rfl hMulVecY).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem dataAndLawsOfSize_mono2 {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.DataAndLawsOfSize g θ) : S.DataAndLawsOfSize g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5.mono h, hRelBound4⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem bounded_X {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem bounded_one {g : ℕ} {σ : Type} : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem aeval_specialise_option {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent2.specialise2 θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent2.specialise2]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem map_specialise_option {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (GeneratedCotangent2.specialise2 θ q) = GeneratedCotangent2.specialise2 (f θ) q := by
  rw [GeneratedCotangent2.specialise2, GeneratedCotangent2.specialise2]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem proximity_bound_of_empty_boundary {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') (hT : QuantitativeInputs G)
    (derivExpansion : PolynomialDerivativeExpansion) (hGEstimate : BoundedGenericLift G G') (hUnivPoint : BoundedUniversalPoint G) (hGEstimate2 : BoundedDifferentialBasis G)
    (hIntApprox : BoundedIntegralApproximation G) (hSpecHeight : SpecialisedCoordinateHeightBound G) (hDE : BoundedSpecialisationLifting G) (hPBound2 : HomogeneousLocalHeightBound G) (S : ProductCompatibility)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IsGenericPoint2 o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (hSigmaAux5 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.InChart2 o x) (hSigmaX : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    placeLogHeightRatioSum e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        growthValue G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Good G := hIndexJ.1
  obtain ⟨hlt, -, -, hIterate, hsum, -⟩ := growth_closure_properties_hold G hG
  set hxField : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with hxFieldDef
  have hAevalMap2 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval hxField p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hInChartE : S.ω.InChart2 o hxField := ⟨hx.1, by simp [hxField, hx.2.1], fun i => by rw [hAevalMap2, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hmLe5, hξ, -, hbasis, hLinIndep11, hspec, hActionAux⟩ :=
    CosetListReduction.exists_bounded_chart_lift hG hGEstimate S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) hInChartE
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨hasCubeInputSize, hHasXi⟩ : ∃ hasCubeInputSize : S.G.RationalPoint2 Ω, hasCubeInputSize.Has2 ξ :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hS3 : S.DataAndLawsOfSize m θ := dataAndLawsOfSize_mono2 hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := hGEstimate2 S m θ hS3 Ω hasCubeInputSize o ξ T ⟨hξ, hHasXi, hbasis.1, hLinIndep11⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, combined, φ, Φ, U, T', carryDigits, hjZero, hPhiXiEq, hPhiFNe, hSizeBound39, hGenMem4, hcases⟩ :=
    exists_differential_basis_generators hG hT derivExpansion S hΛ (dataAndLawsOfSize_mono2 (hlt m).le hS3) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have hgOneEq : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨hgLeG1, hGg1Le, hchain⟩ := proximity_growth_bounds hIndexJ hJ' hgm (d := finrank ℚ F) hmLe5
  rw [← hgOneEq] at hgLeG1 hGg1Le hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have hLeGOne : G m ≤ g₁ := by rw [hgOneEq]; exact hIterate 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with hCast2
  set jInvariantFormula : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with hPointDef
  set extPoint : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) hxField with hExtPointDef
  have hAevalExt : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval extPoint h = algebraMap F S.E (aeval jInvariantFormula h) := by
    intro h
    rw [map_aeval3]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : SpecializesPolynomialRelations S.E W extPoint := by
    have h := CosetListReduction.specialises_with_constant (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have hSpecialises7 : Specialises2 W jInvariantFormula := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, hAevalExt] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have hNonvanish6 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 →
      aeval jInvariantFormula h ≠ 0 := fun h hb hW h0 => hActionAux h hb hW (by rw [hAevalExt, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) combined with hwDef
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G m) a ∧ Bounded2 (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, bounded_X _ hm1, bounded_one, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.lamSpec i b).2
    · exact ⟨X (some l), 1, bounded_X _ hm1, bounded_one, by simp, by simp [w, hPhiXiEq, W]⟩
  choose numPoly2 denPoly2 hqa hqb hqNonvanish hNumBound2 using hquot
  set pushForward : γ ⊕ Fin (S.r + 1) → F := fun q => aeval jInvariantFormula (numPoly2 q) / aeval jInvariantFormula (denPoly2 q) with hQuotDef
  have hDenomNe4 : ∀ q, aeval jInvariantFormula (denPoly2 q) ≠ 0 := fun q =>
    hNonvanish6 _ ((hqb q).mono (hIterate 1 50 m m (by norm_num) le_rfl)) (hqNonvanish q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → pushForward q = aeval jInvariantFormula t := by
    intro q t ht
    have h0 := hSpecialises7 (denPoly2 q * t - numPoly2 q) (by rw [map_sub, map_mul, ← ht, hNumBound2, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval jInvariantFormula (numPoly2 q) / aeval jInvariantFormula (denPoly2 q) = aeval jInvariantFormula t
    rw [← h0, mul_div_cancel_left₀ _ (hDenomNe4 q)]
  have hRhoBound2 : Homogeneous2 fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', hOneLeE4⟩ := S.homogeneous i
    exact ⟨e', hOneLeE4.map f⟩
  have hLambdaBound : ∀ b, (S.ω.baseChange2 f).Λ b = ∅ := hΛ
  have hCardLe37 : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := carryDigits.2.1
    omega
  let E' : IndependentParameterField := { K := K', τ := U ⊕ T', y := combinedParameters c U combined T', indep := carryDigits.2.2.2.2.1 }
  have product_le_saturatedFamily : E'.StructuralData (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (hSizeBound39 j).mono (hlt g₁).le
      · exact (carryDigits.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, hBoundAux5, hHomog4, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w product_le_saturatedFamily hGenMem4
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← map_aeval3 φ w h]
    exact (map_ne_zero φ).2 hHomog4
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have hSix2 : G (G g₁) = G^[6] m := by rw [hgOneEq]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := hIterate 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← hgOneEq]; omega).trans
        (hIterate 4 7 m m (by norm_num) le_rfl)
    have b1 := (hsum 6 m _ _ a1 (hSix2 ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have b2 := (hsum 7 m _ _ b1 a3).1
    exact (hsum 8 m _ _ b2 b2).2.2.2.2.2.trans (hIterate 9 50 m m (by norm_num) le_rfl)
  have hQuotNe : aeval pushForward h ≠ 0 := by
    have h1 := CosetListReduction.specialise_quotients_aeval_ne_zero hG hM W extPoint hActionAux numPoly2 denPoly2 (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) hqNonvanish hNumBound2 h hBoundAux5 hφw
    have e : (fun j => aeval extPoint (numPoly2 j) / aeval extPoint (denPoly2 j)) = fun j => algebraMap F S.E (pushForward j) := by
      funext j
      simp only [pushForward, hAevalExt, map_div₀]
    rw [e, ← map_aeval3 (algebraMap F S.E) pushForward h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, hwAux5, -, -, hPowerIdentity, -⟩ := CosetListReduction.exists_specialisation_of_roots W extPoint hWx numPoly2 denPoly2
    (fun q => φ (w q)) (fun q => by rw [hAevalExt]; exact (map_ne_zero _).2 (hDenomNe4 q)) hNumBound2 (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have hSpecQuot : Specialises2 w pushForward := by
    have h1 := CosetListReduction.specialises_of_common_coordinates A ψ (fun q => φ (w q)) hwAux5 pushForward fun q => by
      rw [hPowerIdentity q, hAevalExt, hAevalExt, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← map_aeval3 φ w p, hp, map_zero])
  obtain ⟨z', hExpansion, hVal2⟩ := hz F pushForward hSpecQuot hQuotNe
  have hValXi2 : ∀ l, z'.val (combined l) = x l := fun l => by
    rw [show combined l = w (Sum.inr l) from rfl, hVal2, hcons (Sum.inr l) (X (some l)) (by simp [w, hPhiXiEq, W])]
    simp [jInvariantFormula]
  have hThetaVal : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← hjZero, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, hVal2,
      hcons (Sum.inl j₀) (X none) (by simp [w, hjZero, hPhiFNe, W])]
    simp [jInvariantFormula]
  have hMemA6 : ∀ q, w q ∈ z'.A := fun q => (hExpansion _ (product_le_saturatedFamily.2.2 q)).1
  have hEvalCompat5 : ∀ i, z'.val (aeval combined (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := hSigmaAux5 i
    rw [← hq, map_specialise_option, aeval_specialise_option, aeval_specialise_option]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) combined) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, hjZero]
    rw [e, val_aeval z' _ (fun o => by
      cases o with
      | none => exact hMemA6 (Sum.inl j₀)
      | some l => exact hMemA6 (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, hjZero])).trans hThetaVal
    | some l => exact hValXi2 l
  have hEvalMap6 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval combined (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [hPhiFNe]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, hPhiXiEq]
  have hExistsNe3 : ∃ i, aeval combined (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hSigmaX
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← hEvalMap6, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, hAevalMap2] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have hTransfer26 : ∀ i, PolynomialOfSize g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, hBetaAux18, hq⟩ := hSigmaAux5 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (hBetaAux18.rename _).mono hgLeG1, ?_⟩
    rw [← hq, map_specialise_option, aeval_rename, GeneratedCotangent2.specialise2]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [hjZero])
  have hExpandEq := importedLogForms.baseChangeChartProperty derivExpansion S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o combined
    Φ.inChart
  have hOpenInter := importedLogForms.valuation_witness_of_nonzero_eval hRhoBound2 Φ hLambdaBound (fun i => ⟨e, (hσ i).map f⟩) hExistsNe3
  have key := hPBound2 g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) hRhoBound2 (S.ω.baseChange2 f) K' o combined Φ U T' carryDigits hExpandEq ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans hgLeG1) hTransfer26 hOpenInter F z' hExpansion V
  have hxv : (fun l => z'.val (combined l)) = x := funext hValXi2
  have hValSigma : (fun i => z'.val (aeval combined (map f (σ i)))) = fun i => aeval x (σ i) := funext hEvalCompat5
  rw [hxv, hValSigma] at key
  unfold importedLogForms.localHeightAllowance at key
  rw [boundary_count_eq_zero_of_empty _ hLambdaBound, zero_add] at key
  have hLeGFifth : G m ≤ G^[5] m := hIterate 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, hVal2]
    exact specialised_quotient_height_bound hG hT hUnivPoint hIntApprox hSpecHeight S hΛ hS3 K o₁ ζ hgen Γ F x hSpecialises7 hNonvanish6 (φ (w (Sum.inl j))) (hcases j)
      (numPoly2 _) (denPoly2 _) ((hqa _).mono hLeGFifth) ((hqb _).mono hLeGFifth) (hqNonvanish _) (hNumBound2 _)
  set d := finrank ℚ F with hd
  set BoxInputIndex := 1 + Real.log |(discr F : ℝ)| with hLocalBound
  set B := (G^[30] (m + d) : ℝ) with hBDef
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hLBound2 : 0 ≤ BoxInputIndex := by linarith
  have hProductAux4 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hhNonneg2 : 0 ≤ logHeight x := logHeight_nonneg x
  have hCardLe8 : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have hB2 : 0 ≤ B * BoxInputIndex := mul_nonneg (Nat.cast_nonneg _) hLBound2
  have hSumEq : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * BoxInputIndex) := by
    calc _ ≤ ∑ _j : γ, B * BoxInputIndex := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * BoxInputIndex) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCardLe8 hB2
  have hgAux : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgLeG1 1)
  have t1 := mul_le_mul_of_nonneg_right hgAux hhNonneg2
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast hGg1Le) hProductAux4
  have hEstimate13 : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * BoxInputIndex)) :=
    mul_le_mul_of_nonneg_left hSumEq (Nat.cast_nonneg _)
  have hSizeCombine : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [hBDef]
    exact_mod_cast hchain
  have zilber_pink_of_orthogonal_to_both := mul_le_mul_of_nonneg_right hSizeCombine hLBound2
  have hEstimate12 : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * BoxInputIndex = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * BoxInputIndex)) + G (g₁ + d) * BoxInputIndex := by ring
  unfold growthValue
  linarith [key, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, hEstimate12]

end EmptyBoundaryProximityReduction

open EmptyBoundaryProximityReduction in
theorem empty_boundary_proximity_reduction : EmptyBoundaryProximityReduction := by
  intro derivExpansion G G' G'' hIndexJ hJ' hT hGEstimate hUnivPoint hGEstimate2 hIntApprox hSpecHeight hDE hPBound2 g k _ _ θ r ι _ ρ hρ ω G₀ homogeneous_eq_span_variable_pow hClosed4 hΛ hsize hDistEq K _ _ o
    ζ hgen ι' _ σ e hσ hcard hSigmaAux5 F _ _ _ z hZNonneg3 hzρ hOLtFSigma V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hZNonneg3 (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with hxDef
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hp _ _
  have hMain7 : placeLogHeightRatioSum e z (fun i => aeval z (σ i)) V = placeLogHeightRatioSum e x (fun i => aeval x (σ i)) V := by
    have h := proximity_sum_smul e x (fun i => aeval x (σ i)) hb V
    simp only [hxDef, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [hMain7, ← hh]
  have hx : ω.InChart2 b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', hOneLeE4⟩ := hρ i
    rw [hxs hOneLeE4, hzρ i, mul_zero]⟩
  have hSigmaX : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := hOLtFSigma
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact proximity_bound_of_empty_boundary hIndexJ hJ' hT derivExpansion hGEstimate hUnivPoint hGEstimate2 hIntApprox hSpecHeight hDE hPBound2
    ⟨k, r, ι, ρ, hρ, ω, G₀, homogeneous_eq_span_variable_pow, hClosed4, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, hDistEq⟩ K o ζ hgen hσ hcard hSigmaAux5 F
    x hx hSigmaX V

end ArithmeticResults.LogCotangent2
