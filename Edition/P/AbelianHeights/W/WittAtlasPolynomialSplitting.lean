/- Reading edition
Uses homogenized evaluation and quotient norms of derivatives to establish separability
and derive a splitting criterion for monic atlas polynomials under the assumed root
hypothesis.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

section Lemmas7

variable {ι A : Type} [CommRing A]

private lemma monomial_eq_pow_mul_rescaled (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ markedDegree T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, markedDegree, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma eval_homogenize_eq_pow_mul (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (homogenize14 T n E) =
      f n ^ E.support.sup (markedDegree T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [homogenize14, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), monomial_eq_pow_mul_rescaled T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := markedDegree T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end Lemmas7

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma not_common_of_side_variable {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'}
    (h : isCopyCoord c t) : ¬ isTransitionCoord t := by
  rcases t with ⟨c', v⟩ | t
  · simp [isTransitionCoord]
  · simp [isCopyCoord] at h

private lemma true_chart_var_not_false {t : AtlasAssembly 𝒞 d₀ d'} (h : isCopyCoord true t) :
    ¬ isCopyCoord false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [isCopyCoord] at h
  · simp only [isCopyCoord] at h ⊢
    simp [h]
  · simp [isCopyCoord] at h

private lemma not_side_variable_den (c c' : Bool) :
    ¬ isCopyCoord c (den c' : AtlasAssembly 𝒞 d₀ d') := by
  simp [isCopyCoord, den]

private lemma aux_den_not_chart_var (c : Bool) :
    ¬ isCopyCoord c (sharedDen : AtlasAssembly 𝒞 d₀ d') := by
  simp [isCopyCoord, sharedDen]

private lemma aux_den_not_auxiliary : ¬ isTransitionCoord (sharedDen : AtlasAssembly 𝒞 d₀ d') := by
  simp [isTransitionCoord, sharedDen]

private lemma exists_aeval_homogenize_eq_mul (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x sharedDen)) (E : CoordPoly 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (homogenizeAll E) = k * evalAtPoint3 x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : AtlasAssembly 𝒞 d₀ d' → WittVector p S,
      g = fun t => if isCopyCoord true t then dehomogenizedPoint x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : AtlasAssembly 𝒞 d₀ d' → WittVector p S,
      g = fun t => if isTransitionCoord t then x t else dehomogenizedPoint x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [not_side_variable_den, ↓reduceIte]
  have v₂ : g₂ sharedDen = x sharedDen := by
    rw [hg₂]
    simp only [aux_den_not_auxiliary, dehomogenizedPoint, aux_den_not_chart_var, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if isCopyCoord true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : isCopyCoord true t
    · simp only [h, dehomogenizedPoint, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if isCopyCoord false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : isCopyCoord false t
    · have h₁ := not_common_of_side_variable h
      have h₂ : ¬ isCopyCoord true t := fun h' => true_chart_var_not_false h' h
      simp only [h, h₁, h₂, dehomogenizedPoint, ↓reduceIte]
    · by_cases h' : isTransitionCoord t
      · have h₂ : ¬ isCopyCoord true t := fun h'' => not_common_of_side_variable h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : isCopyCoord true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, dehomogenizedPoint, ↓reduceIte]
  have e₃ : ∀ t, dehomogenizedPoint x t =
      if isTransitionCoord t then g₂ t * Ring.inverse (g₂ sharedDen) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : isTransitionCoord t
    · have h₁ : ¬ isCopyCoord true t := fun h' => not_common_of_side_variable h' h
      have h₂ : ¬ isCopyCoord false t := fun h' => not_common_of_side_variable h' h
      simp only [h, h₁, h₂, dehomogenizedPoint, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have secondVolume : IsUnit (g₂ sharedDen) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, homogenizeAll, eval_homogenize_eq_pow_mul _ _ _ x g₁ ht e₁,
    eval_homogenize_eq_pow_mul _ _ _ g₁ g₂ u₁ e₂, eval_homogenize_eq_pow_mul _ _ _ g₂ (dehomogenizedPoint x) secondVolume e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma isUnit_coeff_zero_of_mul {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma map_remainder_coeff {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (resultantDet c d h) = resultantDet (c.map f) d (h.map f) := by
  unfold resultantDet
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, quotientMulMatrix, remCoeffs,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma quotientNorm_eq_zero_of_annihilator {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (hDegLt11 : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    resultantDet c c.natDegree h = 0 := by
  unfold resultantDet
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, hDegLt11⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree hDegLt11]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, quotientMulMatrix, remCoeffs, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma separable_of_derivative_norm_ne_zero {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : resultantDet c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have hcAux : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcAux
    exact hc.ne_zero hcAux.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (quotientNorm_eq_zero_of_annihilator hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← hcAux]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← hcAux]
    rw [hs]
    ring

private lemma monic_eq_prod_of_distinct_roots {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (hRoots16 : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (hRoots16 σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have hProdBound := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at hProdBound
  rw [← hProdBound]
  rfl

private lemma monic_side_polynomial (c : Bool) :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma atlas_polynomial_natDegree (c : Bool) :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold extMinpoly
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem atlas_splitting_of_root_hypothesis : splittingRootsReduction := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  simp only [nondegeneracyPoly, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := isUnit_coeff_zero_of_mul hunit
  obtain ⟨hunit, -⟩ := isUnit_coeff_zero_of_mul hunit
  obtain ⟨hunit, -⟩ := isUnit_coeff_zero_of_mul hunit
  obtain ⟨hden, hnorm⟩ := isUnit_coeff_zero_of_mul hunit
  obtain ⟨hden, hIdem⟩ := isUnit_coeff_zero_of_mul hden
  obtain ⟨hTrue, hfalse⟩ := isUnit_coeff_zero_of_mul hden
  obtain ⟨hnt, hTail22⟩ := isUnit_coeff_zero_of_mul hnorm
  obtain ⟨hnt, -⟩ := isUnit_coeff_zero_of_mul hnt
  obtain ⟨hnt, -⟩ := isUnit_coeff_zero_of_mul hnt
  obtain ⟨hTail22, -⟩ := isUnit_coeff_zero_of_mul hTail22
  obtain ⟨hTail22, -⟩ := isUnit_coeff_zero_of_mul hTail22
  have hdisc : IsUnit ((MvPolynomial.aeval x (homogenizeAll (resultantDet (extMinpoly c) d'
      (derivative (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [hTail22, hnt]
  obtain ⟨k, hk⟩ := exists_aeval_homogenize_eq_mul x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hTrue.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hIdem.ne_zero)
    (resultantDet (extMinpoly c) d' (derivative (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have hVal2 := (isUnit_coeff_zero_of_mul hdisc).2
  have hMon := (monic_side_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)
  have hdeg :
      ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).natDegree = d' := by
    rw [(monic_side_polynomial c).natDegree_map, atlas_polynomial_natDegree]
  rw [map_remainder_coeff _ (monic_side_polynomial c), ← derivative_map] at hVal2
  change IsUnit (WittVector.constantCoeff _) at hVal2
  rw [map_remainder_coeff _ hMon, ← derivative_map] at hVal2
  have hsep := separable_of_derivative_norm_ne_zero (hMon.map _)
    (by rw [hMon.natDegree_map WittVector.constantCoeff, hdeg]; exact hVal2.ne_zero)
  obtain ⟨ρ, hRoots16, hinj, hRootData⟩ := hroots p S d' _ hMon hdeg hsep
  refine ⟨ρ, monic_eq_prod_of_distinct_roots hMon hdeg ρ ?_ hRoots16, hinj, hRootData⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end ArithmeticCore.AbelianHeights2
