/- Reading edition
Combines bounded universal points, integral approximation and specialised coordinate
estimates to bound the height of a polynomial quotient using field degree and
discriminant.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.A.AssemblyOfBoundedCosetLists

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace SpecialisedQuotientHeight

private theorem dataAndLawsOfSize_mono {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.DataAndLawsOfSize g θ) :
    S.DataAndLawsOfSize g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5.mono h, hRelBound4⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quotOfSize_mono3 {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : QuotOfSize2 e w t) : QuotOfSize2 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem eval_eq_zero_of_specialises2 {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises2 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let reindex2 : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ reindex2 (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp reindex2 =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ reindex2 (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ reindex2 (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp reindex2)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private def homogenizedExponent {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem homogenizedExponent_inl {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : homogenizedExponent d m (Sum.inl j) = m j :=
  rfl

private theorem complemented_exponent_inr {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    homogenizedExponent d m (Sum.inr j) = d - m j :=
  rfl

private def homogenizeSplit {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (homogenizedExponent d m) (f.coeff m)

private theorem sum_le_of_mem_support_of_totalDegree_le {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem aeval_homogenize_eq_prod_pow_mul {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (homogenizeSplit d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [homogenizeSplit, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hMJ : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (sum_le_of_mem_support_of_totalDegree_le hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [homogenizedExponent_inl, complemented_exponent_inr, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hMJ j)]
  rw [this]
  ring

private theorem specialises_quotients {ι κ K L : Type} [Field K] [Field L] [Fintype κ] {W : ι → K} {x : ι → L}
    (hWx : Specialises2 W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → K) (hb : ∀ j, aeval x (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) :
    Specialises2 w fun j => aeval x (a j) / aeval x (b j) := by
  intro f hf
  have hcomp : ∀ {M : Type} [CommRing M] (v : ι → M), aeval v (aeval (Sum.elim a b) (homogenizeSplit f.totalDegree f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (homogenizeSplit f.totalDegree f) := by
    intro M _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun g => aeval g (homogenizeSplit f.totalDegree f)) (funext fun n => by cases n <;> rfl)
  have hW : aeval W (aeval (Sum.elim a b) (homogenizeSplit f.totalDegree f)) = 0 := by
    rw [hcomp, aeval_homogenize_eq_prod_pow_mul le_rfl _ _ w fun j => (hw j).symm, hf, mul_zero]
  have hx := hWx _ hW
  rw [hcomp, aeval_homogenize_eq_prod_pow_mul le_rfl _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hb j
    field_simp] at hx
  exact (mul_eq_zero.1 hx).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j))

private theorem eq_of_specialises {τ K L : Type} [CommRing K] [CommRing L] {w : τ → K} {w' : τ → L}
    (h : Specialises2 w w') {i j : τ} (hij : w i = w j) : w' i = w' j := by
  have h' := h (X i - X j) (by simp [hij])
  simpa [sub_eq_zero] using h'

end SpecialisedQuotientHeight

open SpecialisedQuotientHeight CosetListReduction in
theorem specialised_quotient_height_bound {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hUnivPoint : BoundedUniversalPoint G) (hIntApprox : BoundedIntegralApproximation G)
    (hSpecHeight : SpecialisedCoordinateHeightBound G) (S : ProductCompatibility) (hΛ : ∀ b, S.ω.Λ b = ∅) {m : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize m θ)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsGenericPoint2 o₁ ζ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.DifferentialBasisData (G m) θ P o ξ C) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] (x : Fin (S.r + 1) → F)
    (hspec : Specialises2 (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ)
      fun i => i.elim (algebraMap S.k F θ) x)
    (hNonvanish16 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 →
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) h ≠ 0)
    (t : Ω) (ht : t = algebraMap S.k Ω θ ∨ (∃ i, t = algebraMap C Ω (Γ.u i)) ∨ ∃ i b, t = algebraMap S.E Ω (Γ.lam i b))
    (a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ) (ha : Bounded2 (G^[5] m) a) (hb : Bounded2 (G^[5] m) b)
    (hbEval : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b ≠ 0)
    (hEvalMul2 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b * t =
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) a) :
    logHeight₁ (aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) a /
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) b) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hlt, -, -, hIterate, hsum, -⟩ := growth_closure_properties_hold G hG
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  letI : Algebra F Ω := (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  have hDataSize : S.DataAndLawsOfSize (G m) θ := dataAndLawsOfSize_mono (hlt m).le hS
  obtain ⟨K₀, _, _, _, _, Z, pt0, zetaZero, T₀, hDataZ, hZNondeg⟩ := hUnivPoint S m θ hS K o₁ ζ hgen
  obtain ⟨N, n, oDoublePrime, y, hNLeMul, hy, hint⟩ := hIntApprox S (G m) θ hDataSize K₀ Z pt0 zetaZero T₀ hDataZ hZNondeg Ω C P o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, Γ.inChart.1, by rw [Γ.inChart.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hAuxSpec2, hDiffSpec2, hDifferentialSpec⟩ := differential_data_of_compatible_values S C Γ hN n oDoublePrime y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := hIterate 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := hIterate 2 3 m m (by norm_num) le_rfl
  have hFour : G m ≤ G^[4] m := hIterate 1 4 m m (by norm_num) le_rfl
  have hTwentyFour : G (G m) ≤ G^[4] m := hIterate 2 4 m m (by norm_num) le_rfl
  have hPowLe2 : G m ≤ G^[5] m := hIterate 1 5 m m (by norm_num) le_rfl
  have hPowerEstimate5 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have hOneLeM3 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hIterate 1 2 m m (by norm_num) le_rfl)
  have hIterateLe : G^[5] m ≤ G^[50] m := hIterate 5 50 m m (by norm_num) le_rfl
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hSpec80, -⟩ := hS
    exact hSpec80.2.2.2.1
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hSpec80, -⟩ := hS
    exact hSpec80.2.2.2.2.2.1
  have hSumLeG3 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (hIterate 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 hNLeMul).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, hBoundAux5, hHeightEq6, coordFun⟩ := hSpecHeight S (G^[3] m) θ (dataAndLawsOfSize_mono ((hlt m).le.trans h13) hS) C Γ.a N Γ.p Γ.u n oDoublePrime
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hSumLeG3 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptional_mono h13 (Γ.lamSpec i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => hAuxSpec2 j D i⟩) hDiffSpec2
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : IndependentParameterField := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  have hIndexCard3 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
  set jInvariantFormula : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x
  have hGradedG : EB.StructuralData (G^[4] m) W := by
    refine ⟨hIndexCard3, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algOfSize_theta hS v).mono (((hlt m).le.trans hFour))
      · exact (Γ.size l).mono hFour
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let exists_homogeneous_form : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) fun i => algebraMap C Ω (Γ.u i)
  have hquot : ∀ q, QuotOfSize2 (G^[5] m) W (exists_homogeneous_form q) := by
    rintro ((_ | (⟨i, c⟩ | ⟨j, l⟩)) | i)
    · refine ⟨X none, 1, ((polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (hOneLeM3.trans (hIterate 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : exists_homogeneous_form (Sum.inl (some (Sum.inl (i, c)))) = algebraMap S.E Ω (Γ.lam i c) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quotOfSize_mono3 hPowLe2 (Γ.lamSpec i c).2
    · exact quotOfSize_mono3 hPowerEstimate5 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ hGradedG
        ((alg_of_size_algebra_map_sum_left _ ((hy j).2.2.2.1 l).1).mono hTwentyFour) ((hy j).2.2.2.1 l).2)
    · exact quotOfSize_mono3 hPowLe2 (Γ.quot i)
  choose numPoly2 denPoly2 hqa hqb hqNonvanish hNumBound2 using hquot
  let wt : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → Ω :=
    fun q => q.elim t exists_homogeneous_form
  let composed_coordinate_bound_le_ack : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim a numPoly2
  let dens : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim b denPoly2
  have hNumDenBounded : ∀ q, Bounded2 (G^[5] m) (composed_coordinate_bound_le_ack q) ∧ Bounded2 (G^[5] m) (dens q) := by
    rintro (_ | q)
    · exact ⟨ha, hb⟩
    · exact ⟨hqa q, hqb q⟩
  have hWAux9 : ∀ q, aeval W (dens q) ≠ 0 := by
    rintro (_ | q)
    · exact hbEval
    · exact hqNonvanish q
  have hwt : ∀ q, aeval W (dens q) * wt q = aeval W (composed_coordinate_bound_le_ack q) := by
    rintro (_ | q)
    · exact hEvalMul2
    · exact hNumBound2 q
  have hbx : ∀ q, aeval jInvariantFormula (dens q) ≠ 0 := fun q => hNonvanish16 _ ((hNumDenBounded q).2.mono hIterateLe) (hWAux9 q)
  let pushForward : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → F :=
    fun q => aeval jInvariantFormula (composed_coordinate_bound_le_ack q) / aeval jInvariantFormula (dens q)
  have hSpec27 : Specialises2 wt pushForward := specialises_quotients hspec composed_coordinate_bound_le_ack dens wt hbx hwt
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)),
      Specialises2 (wt ∘ e) (pushForward ∘ e) := by
    intro ι₀ e f hf
    have h := hSpec27 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  have hIndexCardLe : Fintype.card (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ≤
      G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have hgAux16 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp hgAux16).2.1
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hIterate 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNLeMul hrLe10).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (hIterate 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha' : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (hIterate 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha').1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hFiveLeSix : G^[5] m ≤ G^[6] m := hIterate 5 6 m m (by norm_num) le_rfl
    linarith
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a))) ≤ G^[50] m := by
    intro g'' hPow26
    have h6 := (hsum 6 m _ _ (hIterate 5 6 m m (by norm_num) le_rfl) hPow26).1
    have h7 := (hsum 7 m _ _ h6 (hIndexCardLe.trans (hIterate 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := hIterate 9 50 m m (by norm_num) le_rfl
  have hNonzero : ∀ (f : MvPolynomial (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ℤ)
      (g'' : ℕ), g'' ≤ G^[6] m → Bounded2 g'' f → aeval wt f ≠ 0 → aeval pushForward f ≠ 0 :=
    fun f g'' hg hf hfw => specialise_quotients_aeval_ne_zero hG (hM g'' hg) W jInvariantFormula hNonvanish16 composed_coordinate_bound_le_ack dens hNumDenBounded wt hWAux9 hwt f hf hfw
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => pushForward (some (Sum.inl i))
  have hRegion2 : Specialises2 W' x' := by
    intro f hf
    have h := hSpec27 (rename (some ∘ Sum.inl) f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have hCoeffLe5 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hIterate 4 5 m m (by norm_num) le_rfl
  have hNotExceptional4 : aeval x' hh ≠ 0 := by
    have h := hNonzero (rename (some ∘ Sum.inl) hh) (G (G^[3] m)) (hCoeffLe5.trans (hIterate 5 6 m m (by norm_num) le_rfl))
      (hBoundAux5.rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ W') hh ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hHeightEq6 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  have hIntegral44 : ∀ w ∉ (∅ : Finset (FinitePlace F)),
      ∃ j, IntegralAtFinitePlace S.ω.Λ w fun l => x' (some (.inr (j, l))) := by
    intro w _
    refine ⟨⟨0, hN⟩, ?_⟩
    have h1 : x' (some (.inr (⟨0, hN⟩, oDoublePrime ⟨0, hN⟩))) = 1 := by
      have h := hRegion2 (X (some (.inr (⟨0, hN⟩, oDoublePrime ⟨0, hN⟩))) - 1) (by
        simp only [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 (hy ⟨0, hN⟩).2.2.1.2.1)
      simpa [sub_eq_zero] using h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l => w (x' (some (.inr (⟨0, hN⟩, l))))) Finset.univ_nonempty
    refine ⟨l, hΛ l, fun h0 => ?_, fun l' => hl l' (Finset.mem_univ _)⟩
    have hAtZero : x' (some (.inr (⟨0, hN⟩, l))) = 0 := h0
    have h2 := hl (oDoublePrime ⟨0, hN⟩) (Finset.mem_univ _)
    rw [h1, hAtZero, map_one, map_zero] at h2
    norm_num at h2
  have hbound := coordFun F x' hRegion2 hNotExceptional4 ∅ hIntegral44
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  set d := finrank ℚ F
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hdFive : d ≤ G^[5] (m + d) := (by omega : d ≤ m + d).trans (hIterate 0 5 (m + d) (m + d) (by norm_num) le_rfl)
  have hG2 : G (G^[3] m + d) ≤ G^[5] (m + d) := by
    have h3 : G^[3] m ≤ G^[3] (m + d) := hIterate 3 3 m (m + d) le_rfl (by omega)
    have hCubeLe2 : d ≤ G^[3] (m + d) := (by omega : d ≤ m + d).trans (hIterate 0 3 (m + d) (m + d) (by norm_num) le_rfl)
    have h4 := (hsum 3 (m + d) _ _ h3 hCubeLe2).1
    exact (hsum 4 (m + d) _ _ h4 h4).2.2.2.2.2
  have hB : ∀ i, logHeight₁ (x' i) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := fun i =>
    (Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (x' j)) (Finset.mem_univ i)).trans hbound
  have hDiscrBound6 : (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G^[30] (m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast hG2.trans (hIterate 5 30 (m + d) (m + d) (by norm_num) le_rfl)
  have heq : ∀ q q', wt q = wt q' → pushForward q = pushForward q' := fun q q' h => eq_of_specialises hSpec27 h
  show logHeight₁ (pushForward none) ≤ _
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · rw [heq none (some (Sum.inl none)) (IsScalarTower.algebraMap_apply S.k C Ω θ)]
    exact (hB none).trans hDiscrBound6
  swap
  · rw [heq none (some (Sum.inl (some (Sum.inl (i, c))))) (IsScalarTower.algebraMap_apply S.E C Ω (Γ.lam i c))]
    exact (hB _).trans hDiscrBound6
  ·
    rw [heq none (some (Sum.inr i)) rfl]
    let secondStandardForm : Fin N × Fin (S.r + 1) → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) :=
      fun q => some (Sum.inl (some (Sum.inr q)))
    have hCardBound8 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
      have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hIterate 1 2 m m (by norm_num) le_rfl))
      have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNLeMul hrLe10).2.1
      have hca := Γ.card
      have ha' : Γ.a + 1 ≤ G^[3] m :=
        ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
          (hIterate 2 3 m m (by norm_num) le_rfl)
      have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha').1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith
    obtain ⟨baseParam, hCoeffBounded, hExistsCoeff, hEachNondegenerate⟩ := exists_bounded_reverse_relation hT.1 hG (E := S.E) Γ.u hu
      (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) hCardBound8
      (fun q => ((hy q.1).2.2.2.1 q.2).1.mono hTwentyFour) (fun D hD => hDifferentialSpec D fun j l => hD (j, l)) i
    have hSixBound4 : G (G (G^[4] m)) ≤ G^[6] m := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
    have hHtBound4 : StatementData.ht (pushForward (some (Sum.inr i))) ≤
        G (G (G (G^[4] m))) * (1 + ∑ q, StatementData.ht (pushForward (secondStandardForm q))) := by
      refine hT.2.2.2.2.2.2.1 _ F _ (fun q => pushForward (secondStandardForm q)) _ baseParam hCoeffBounded ?_ ?_
      · obtain ⟨k, hk⟩ := hExistsCoeff
        refine ⟨k, ?_⟩
        have h := hNonzero (rename secondStandardForm (baseParam.coeff k)) _ hSixBound4 ((hCoeffBounded.2 k).rename _) (by
          rw [aeval_rename]
          change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
          rw [aeval_algebraMap_apply]
          exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
        rwa [aeval_rename] at h
      · have hOmegaPos := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) baseParam (Γ.u i) hEachNondegenerate
        have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) secondStandardForm)
        rw [show wt ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) secondStandardForm) =
            fun o => o.elim (wt (some (Sum.inr i))) (wt ∘ secondStandardForm) from funext fun o => by cases o <;> rfl,
          show pushForward ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) secondStandardForm) =
            fun o => o.elim (pushForward (some (Sum.inr i))) (pushForward ∘ secondStandardForm) from funext fun o => by cases o <;> rfl] at hs
        exact eval_eq_zero_of_specialises2 hs baseParam hOmegaPos
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hdl : ∀ z : F, logHeight₁ z = (d : ℝ) * StatementData.ht z := fun z => by
      show _ = (d : ℝ) * (logHeight₁ z / d)
      field_simp
    have hY : (d : ℝ) * ∑ q, StatementData.ht (pushForward (secondStandardForm q)) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
      have hEstimate12 : (d : ℝ) * ∑ q, StatementData.ht (pushForward (secondStandardForm q)) = ∑ q, logHeight₁ (x' (some (Sum.inr q))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (hdl _).symm
      have hSumHeight3 : ∑ q, logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ j, logHeight₁ (x' j) := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have h1 := Height.zero_le_logHeight₁ (x' none)
        have h2 : 0 ≤ ∑ c, logHeight₁ (x' (some (Sum.inl c))) :=
          Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
        linarith
      rw [hEstimate12]
      exact hSumHeight3.trans hbound
    have h7 : G (G (G (G^[4] m))) ≤ G^[7] (m + d) := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m,
        ← Function.iterate_succ_apply' G 6 m]
      exact hIterate 7 7 m (m + d) le_rfl (by omega)
    have hAddIterateLe : d + G (G^[3] m + d) ≤ G^[7] (m + d) :=
      ((hsum 5 (m + d) _ _ hdFive hG2).1).trans (hIterate 6 7 (m + d) (m + d) (by norm_num) le_rfl)
    have hProdBound : G (G (G (G^[4] m))) * (d + G (G^[3] m + d)) ≤ G^[30] (m + d) :=
      ((hsum 7 (m + d) _ _ h7 hAddIterateLe).2.1).trans (hIterate 8 30 (m + d) (m + d) (by norm_num) le_rfl)
    have hProdAux4 : ((G (G (G (G^[4] m))) : ℕ) : ℝ) * ((d : ℝ) + G (G^[3] m + d)) ≤ G^[30] (m + d) := by
      exact_mod_cast hProdBound
    set L := 1 + Real.log |(discr F : ℝ)|
    set hDoubleG : ℝ := ((G (G (G (G^[4] m))) : ℕ) : ℝ)
    have hCastNonneg7 : 0 ≤ hDoubleG := Nat.cast_nonneg _
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc logHeight₁ (pushForward (some (Sum.inr i))) = (d : ℝ) * StatementData.ht (pushForward (some (Sum.inr i))) := hdl _
      _ ≤ (d : ℝ) * (hDoubleG * (1 + ∑ q, StatementData.ht (pushForward (secondStandardForm q)))) := mul_le_mul_of_nonneg_left hHtBound4 hdNonneg
      _ = hDoubleG * ((d : ℝ) + (d : ℝ) * ∑ q, StatementData.ht (pushForward (secondStandardForm q))) := by ring
      _ ≤ hDoubleG * ((d : ℝ) * L + (G (G^[3] m + d) : ℝ) * L) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY) hCastNonneg7
        nlinarith
      _ = (hDoubleG * ((d : ℝ) + G (G^[3] m + d))) * L := by ring
      _ ≤ (G^[30] (m + d) : ℝ) * L := mul_le_mul_of_nonneg_right hProdAux4 (by linarith)

end ArithmeticResults.LogCotangent2
