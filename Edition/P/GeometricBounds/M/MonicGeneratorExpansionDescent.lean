/- Reading edition
Bounds algebraic size of roots of monic polynomials with controlled coefficients and of
coefficients of split polynomials with bounded roots, combining these into descent of
expansions from a monic generator.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm


namespace expansion_descent_from_monic_generator

theorem alg_of_size_of_injective_map4 {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize2 g (φ ∘ y) (φ x)) : AlgOfSize2 g y x := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨H, hHNonneg, hErrorBound, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem alg_of_size_mono2 {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  exact ⟨H, hHNonneg, (polynomial_bound_properties2 (Option τ) Empty g g' H 0).1 hg hErrorBound, hH⟩

theorem aeval_option_elim_eq_eval_option_equiv_left {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem alg_of_size_of_monic_bounded_root {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : UnivariateCoefficientBound b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : AlgOfSize2 (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNumericalBound⟩ :=
    polynomial_bound_properties2 (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact hNumericalBound _ (by simpa using hb)
  · rw [aeval_option_elim_eq_eval_option_equiv_left]; simpa using hr

theorem alg_of_size_coordinate2 {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : AlgOfSize2 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := polynomial_bound_properties2 (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := polynomial_bound_properties2 (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, h6, -⟩ := polynomial_bound_properties2 (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact h6 (h3 _) (h5 (h3 _))
  · simp

theorem bounded_esymm (m j : ℕ) :
    Bounded2 (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := polynomial_bound_properties2 (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hEstimate13_2, -⟩ :=
    polynomial_bound_properties2 (Fin m) (Finset (Fin m)) j 0 0 0
  have hProdBound : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      Bounded2 j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (hEstimate13_2 _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) hProdBound).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem alg_of_size_coeff_of_split_roots (G : ℕ → ℕ) (hResult2 : Size2.QuotientClosure G) (EB :
    IndependentParameterField) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (hRoot5 : ∀ r ∈ p.roots, AlgOfSize2 b EB.y r) (hdeg : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    AlgOfSize2 (G g2) EB.y (p.coeff k) := by
  have hWitness := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at hWitness
  set j := p.natDegree - k with hjInvDef
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, AlgOfSize2 g2 EB.y (v i) := fun i =>
    alg_of_size_mono2 hb (hRoot5 _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : Bounded2 g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := bounded_esymm R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (polynomial_bound_properties2 _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : Bounded2 g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (polynomial_bound_properties2 (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (hResult2 EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, hWitness, h1, one_mul, hv']
  · refine ⟨_, 1, (polynomial_bound_properties2 _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, hWitness, h1, neg_one_mul, hv', map_neg]

end expansion_descent_from_monic_generator


theorem expansion_descent_from_monic_generator : ExpansionDescentFromMonicGenerator := by
  intro baseField7 G G' hLift2 hL hRepr2 s n X Y ι hι hS
  obtain ⟨-, hResult2, -⟩ := hL
  have hGrowth9 := hLift2.1
  obtain ⟨y, W, ⟨hWAux, hWAt, -, hgen⟩, hFrame, -⟩ := hRepr2 s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have hGenLe : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let hFirstFamily := gen Y.τ
  let K : IntermediateField hFirstFamily Y.K := IntermediateField.extendScalars hGenLe
  let genericFiberComparison : MvPolynomial (Fin n) ℤ →+* hFirstFamily :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : hFirstFamily)).toRingHom
  have hPhiNonneg : (algebraMap hFirstFamily Y.K).comp genericFiberComparison = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [genericFiberComparison]
    · intro i; simp [genericFiberComparison]
  have hy0 : Polynomial.aeval y (W.map genericFiberComparison) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hPhiNonneg]; exact hWAt
  have hint : IsIntegral hFirstFamily y := ⟨W.map genericFiberComparison, hWAux.map genericFiberComparison, by rwa
      [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin hFirstFamily {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional hFirstFamily Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have hCoeffs2 := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element hFirstFamily hprim K
  have hIntegral17 : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have hgDegree : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have hCastC : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin hFirstFamily (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact hCastC k
    · rw [← hCoeffs2]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := hgDegree ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => hCastC k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : IndependentParameterField := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let consequencesOfThetaComparison : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have hWBound : consequencesOfThetaComparison.Monic := hWAux.map _
  have hdvd : g.map e ∣ consequencesOfThetaComparison := by
    have h1 : minpoly K y ∣ (W.map genericFiberComparison).map (algebraMap hFirstFamily K) :=
      (minpoly.dvd_map_of_isScalarTower hFirstFamily K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd hFirstFamily y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map genericFiberComparison).map (algebraMap hFirstFamily K)).map (algebraMap K Y.K)).map e) =
        consequencesOfThetaComparison := by
      simp only [Polynomial.map_map, consequencesOfThetaComparison]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [genericFiberComparison, e]
    rwa [h3] at h2
  have hg4 : (g.map e).Monic := ((minpoly.monic hIntegral17).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hDegreeFormula2 : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, hgDegree]
  have hle : (g.map e).roots ≤ consequencesOfThetaComparison.roots := Polynomial.roots.le_of_dvd hWBound.ne_zero hdvd
  have hSizeBound : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' consequencesOfThetaComparison
    have a3 : consequencesOfThetaComparison.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have hMulLeftLe := hFrame.1
    omega
  have hRoot5 : ∀ r ∈ (g.map e).roots, AlgOfSize2 (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : consequencesOfThetaComparison.IsRoot r := (Polynomial.mem_roots hWBound.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply expansion_descent_from_monic_generator.alg_of_size_of_monic_bounded_root (e ∘ Y.τ) W hWAux hFrame r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨BinaryPolynomial2, hP2⟩ : ∃ BinaryPolynomial2, 2 ^ G s = BinaryPolynomial2 := ⟨_, rfl⟩
  obtain ⟨g2, hgTwo3⟩ : ∃ g2, g2 = 2 * G s + 1 + BinaryPolynomial2 := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have b1 : G s ≤ G^[1] s := le_rfl
    have b2 : 2 ≤ G^[1] s := by
      have := hGrowth9.add_two_le_growth s; simp only [Function.iterate_one]; omega
    have first_index_card_le_two_pow_T : 2 * G s ≤ G^[2] s := hGrowth9.val_prod_le_add b2 b1
    have first_construction_cost_le_size : 1 ≤ G^[2] s := hGrowth9.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have first_size_le_two_pow_T : 2 * G s + 1 ≤ G^[3] s :=
        hGrowth9.val_add_le first_index_card_le_two_pow_T first_construction_cost_le_size
    have hFirstBound : BinaryPolynomial2 ≤ G^[3] s := hP2 ▸ hGrowth9.up (hGrowth9.two_pow_le_growth b1) (by norm_num)
    have hSecondBound : g2 ≤ G^[4] s := hgTwo3 ▸ hGrowth9.val_add_le first_size_le_two_pow_T hFirstBound
    exact hLift2.le (hGrowth9.growth_le_step hSecondBound) (by norm_num)
  have hCoeffBound : ∀ k, AlgOfSize2 (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [hDegreeFormula2]; omega
    have hPAux10 : 2 ^ M ≤ BinaryPolynomial2 := hP2 ▸ Nat.pow_le_pow_right (by norm_num) hSizeBound
    have hE : AlgOfSize2 (G g2) EB.y ((g.map e).coeff k) :=
      expansion_descent_from_monic_generator.alg_of_size_coeff_of_split_roots G hResult2 EB _ hg4 hsplit (2 *
          G s + 1) M g2 hRoot5 hDegreeFormula2.le
        (by omega) (hgTwo3 ▸ Nat.add_le_add (by omega) hPAux10) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : AlgOfSize2 (G g2) Y.τ (c k) := expansion_descent_from_monic_generator.alg_of_size_of_injective_map4 e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact expansion_descent_from_monic_generator.alg_of_size_mono2 hg2
      (expansion_descent_from_monic_generator.alg_of_size_of_injective_map4 ι ι.injective hY)
  have hsG : s ≤ G s := (hGrowth9.lowerTail s).le
  have hGLePow : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (hGrowth9.lowerTail g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := hGrowth9.add_two_le_growth s
      simpa [w] using expansion_descent_from_monic_generator.alg_of_size_mono2 (g' := G' s) (by omega)
        (expansion_descent_from_monic_generator.alg_of_size_coordinate2 X.τ l)
    · simpa [w] using hCoeffBound k
  · rw [eq_top_iff]; intro x _
    have hx : f x ∈ L := ⟨x, rfl⟩
    rw [hLc] at hx
    have hsub :
        IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) ≤ (gen w).map f := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨X.τ l,
          IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ l, by simp [w]⟩, hfτ l⟩
      · exact ⟨pre k,
          IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ k, by simp [w]⟩, hpre k⟩
    obtain ⟨z, hz, hzx⟩ := hsub hx
    rwa [← hfinj hzx]

end ArithmeticCore.MilnorWood2.Cone
