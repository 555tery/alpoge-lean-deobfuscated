/- Reading edition
Constructs a nonzero elimination polynomial from a determinant and uses the torus minimum
relation to extend eventual nonnegativity across a root-free interval.
-/

import P.Roth.L.LaurentMonomialReductionMatrix
import P.Roth.C.ContinuousRootNonnegativityPropagation
import P.Roth.T.TorusMinimizerCriticalEquation
import P.Roth.L.LeadingCoeffOfUnboundedRoots

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

private lemma abs_cosine_sum_test_le {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : IsOnUnitTorus x) :
    |cosineSumTest D x| ≤ 2 * s := by
  unfold cosineSumTest
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma is_compact_unit_torus (s : ℕ) : IsCompact {x : Fin s → ℂ | IsOnUnitTorus x} := by
  have h : {x : Fin s → ℂ | IsOnUnitTorus x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [IsOnUnitTorus]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma eval_poly_char_poly_eq_det {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((polyCharPoly A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold polyCharPoly
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma poly_char_poly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polyCharPoly (A.map (Polynomial.map f)) = (polyCharPoly A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold polyCharPoly
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma poly_char_poly_ne_zero {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : polyCharPoly A ≠ 0 := by
  have h1 : (polyCharPoly A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold polyCharPoly
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma eval_poly_char_poly_eq_zero_of_eigenvector {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * monomialEval x (centeredIntegerVector D b) =
      y * monomialEval x (centeredIntegerVector D a)) :
    ((polyCharPoly A).map (evalRingHom y)).eval u = 0 := by
  rw [eval_poly_char_poly_eq_det]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => monomialEval x (centeredIntegerVector D b), fun hWitness => ?_, ?_⟩
  · have h := congrFun hWitness (fun _ => ⟨D, by omega⟩)
    simp [centeredIntegerVector, monomialEval] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]


theorem leading_coeff_vanishes_at_torus_min {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ)
    (hNormProd : ∀ x, IsOnUnitTorus x → (laurentPolyEval (fun i => σ (c i)) e x).im = 0)
    {xs : Fin s → ℂ} (hxs : IsOnUnitTorus xs)
    (hMin2 : ∀ x, IsOnUnitTorus x → (laurentPolyEval (fun i => σ (c i)) e xs).re ≤
      (laurentPolyEval (fun i => σ (c i)) e x).re) :
    (polyCharPoly ((laurentReductionMatrix D₀ c e).map (Polynomial.map σ))).leadingCoeff.eval
      ((laurentPolyEval (fun i => σ (c i)) e xs).re : ℂ) = 0 := by
  set A := laurentReductionMatrix D₀ c e with hA
  have hDPos : 0 < exponentRange s D₀ := by simp [exponentRange]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (laurentPolyEval (fun i => σ (c i)) e xs).re ≤ (laurentPolyEval (fun i => σ (c i)) e x).re ∧
      (laurentPolyEval (fun i => σ (c i)) e x).re ≤
        (laurentPolyEval (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (laurentPolyEval (fun i => σ (c i)) e x).im = 0 ∧
      ((polyCharPoly (A.map (Polynomial.map σ))).map
        (evalRingHom (laurentPolyEval (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (exponentRange s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, hWeightedAux, hAevalZero4⟩ :=
      exists_torus_minimizer_critical_eq s m (fun i => σ (c i)) e hNormProd (exponentRange s D₀) t ht
    refine ⟨x, hMin2 x hx, ?_, hNormProd x hx, ?_⟩
    · have h1 := hWeightedAux xs hxs
      have h2 := abs_le.mp (abs_cosine_sum_test_le (exponentRange s D₀) hx)
      have h3 := abs_le.mp (abs_cosine_sum_test_le (exponentRange s D₀) hxs)
      have h4 : cosineSumTest (exponentRange s D₀) xs - cosineSumTest (exponentRange s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine eval_poly_char_poly_eq_zero_of_eigenvector hDPos _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      simpa only [Matrix.map_apply, eval_map] using
        reduction_matrix_eval_mul_monomials D₀ c e he σ _ x hx0 (fun j => hAevalZero4 j) a
  exact leading_coeff_vanishes_of_unbounded_roots (Fin s → Fin (2 * exponentRange s D₀)) (A.map (Polynomial.map σ))
    ((laurentPolyEval (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have hVPos : 0 < V := by rw [hV]; positivity
      have hDAux5 : (1 : ℝ) ≤ (exponentRange s D₀ : ℝ) := by exact_mod_cast hDPos
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((exponentRange s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have htPos : 0 < t := by rw [ht]; positivity
      have htMulEqOne : t * ((exponentRange s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t htPos
      refine ⟨1 / ((t : ℂ) * (exponentRange s D₀ : ℂ)), laurentPolyEval (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (exponentRange s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (exponentRange s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVPos, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : laurentPolyEval (fun i => σ (c i)) e x =
            ((laurentPolyEval (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have hScale28 : ε * (4 * s / ε) = 4 * s := by field_simp
        have hEpsilonV : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hDAux5 (mul_pos htPos hVPos).le]
        nlinarith [mul_lt_mul_of_pos_right hEpsilonV htPos, mul_le_mul_of_nonneg_left htV hε.le]

def torusEliminationPolynomial {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) : S[X] :=
  (polyCharPoly (laurentReductionMatrix D₀ c e)).leadingCoeff.trailingCoeff

theorem torus_elimination_polynomial_ne_zero {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) : torusEliminationPolynomial D₀ c e ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.2 (leadingCoeff_ne_zero.2 (poly_char_poly_ne_zero _))

private lemma continuous_parametric_laurent_re {S : Type} [CommRing S] {s m : ℕ} (σ : S →+* ℂ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // IsOnUnitTorus z} =>
      (laurentPolyEval (fun i => (c i).eval₂ σ (q.1 : ℂ)) e q.2.1).re := by
  have hNonzero : ∀ (z : {z : Fin s → ℂ // IsOnUnitTorus z}) (j : Fin s), z.1 j ≠ 0 := fun z j h0 => by
    have h1 := z.2 j
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold laurentPolyEval monomialEval
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · have h : (fun q : ℝ × {z : Fin s → ℂ // IsOnUnitTorus z} => (c i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((c i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [h]
    exact ((c i).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      _ fun q => Or.inl (hNonzero q.2 j)

theorem torus_nonneg_of_eliminant_ne_zero {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ}
    (D₀ : ℕ) (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (σ : S →+* ℂ) {X₀ : ℝ}
    (hNormProd : ∀ (x : ℝ) (z : Fin s → ℂ), IsOnUnitTorus z →
      (laurentPolyEval (fun i => (c i).eval₂ σ (x : ℂ)) e z).im = 0)
    (hX : ∀ x : ℝ, X₀ < x → (torusEliminationPolynomial D₀ c e).eval₂ σ (x : ℂ) ≠ 0)
    (hRealization : ∀ᶠ x : ℝ in Filter.atTop, ∀ z : Fin s → ℂ, IsOnUnitTorus z →
      0 ≤ (laurentPolyEval (fun i => (c i).eval₂ σ (x : ℂ)) e z).re)
    {x : ℝ} (hx : X₀ < x) {z : Fin s → ℂ} (hz : IsOnUnitTorus z) :
    0 ≤ (laurentPolyEval (fun i => (c i).eval₂ σ (x : ℂ)) e z).re := by
  classical
  set F : ℝ → {z : Fin s → ℂ // IsOnUnitTorus z} → ℝ :=
    fun x z => (laurentPolyEval (fun i => (c i).eval₂ σ (x : ℂ)) e z.1).re with hF
  have hFc : Continuous (Function.uncurry F) := continuous_parametric_laurent_re σ c e
  haveI : CompactSpace {z : Fin s → ℂ // IsOnUnitTorus z} :=
    isCompact_iff_compactSpace.1 (is_compact_unit_torus s)
  have hNonzero : (Set.univ : Set {z : Fin s → ℂ // IsOnUnitTorus z}).Nonempty :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩, trivial⟩
  set μ : ℝ → ℝ := fun x => sInf (F x '' Set.univ) with hμ
  have hMuEq4 : Continuous μ := isCompact_univ.continuous_sInf hFc
  have hMin2 : ∀ x, ∃ z₀ : {z : Fin s → ℂ // IsOnUnitTorus z}, F x z₀ = μ x ∧ ∀ z, μ x ≤ F x z := by
    intro x
    have hK : IsCompact (F x '' Set.univ) :=
      isCompact_univ.image (hFc.comp (Continuous.prodMk_right x))
    obtain ⟨z₀, -, hz₀⟩ := hK.sInf_mem (hNonzero.image _)
    exact ⟨z₀, hz₀, fun z => csInf_le hK.bddBelow ⟨z, trivial, rfl⟩⟩
  set p := (polyCharPoly (laurentReductionMatrix D₀ c e)).leadingCoeff with hp
  obtain ⟨p₁, hp₁⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hLeft12 : p₁.coeff 0 = torusEliminationPolynomial D₀ c e := by
    have h := congrArg (fun q => q.coeff p.natTrailingDegree) hp₁
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    rfl
  set P : ℝ → ℝ → ℂ := fun x y => (p₁.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ) with hPEq
  have hPc : Continuous (Function.uncurry P) := by
    have hPe : Function.uncurry P = fun q : ℝ × ℝ => ∑ k ∈ Finset.range (p₁.natDegree + 1),
        ((p₁.coeff k).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ k := by
      funext q
      simp only [Function.uncurry, hPEq]
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      simp [coeff_map, eval_map]
    rw [hPe]
    exact continuous_finset_sum _ fun k _ =>
      (((p₁.coeff k).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  have hP0 : ∀ x, X₀ < x → P x 0 ≠ 0 := by
    intro x hx
    simp only [hPEq, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map, hLeft12,
      coe_eval₂RingHom]
    exact hX x hx
  have hRoot5 : ∀ x, X₀ < x → μ x = 0 ∨ P x (μ x) = 0 := by
    intro x hx
    obtain ⟨z₀, hz₀, hzMin⟩ := hMin2 x
    have h := leading_coeff_vanishes_at_torus_min D₀ c e he (eval₂RingHom σ (x : ℂ))
      (fun z hz => hNormProd x z hz) z₀.2 (fun z hz => by
        have h1 := hzMin ⟨z, hz⟩
        rw [← hz₀] at h1
        exact h1)
    have hMapEq12 : p.map (eval₂RingHom σ (x : ℂ)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p.natTrailingDegree) h0
      simp only [coeff_map, coeff_zero] at h1
      exact hX x hx h1
    rw [poly_char_poly_map, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact hMapEq12)] at h
    rw [coe_mapRingHom, ← hp, hp₁, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X] at h
    have hF0 : (laurentPolyEval (fun i => (eval₂RingHom σ (x : ℂ)) (c i)) e z₀.1).re = μ x := hz₀
    rw [hF0] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact Or.inl (by exact_mod_cast pow_eq_zero_iff'.1 h2 |>.1)
    · exact Or.inr h2
  have hDerivAux5 : ∀ᶠ x in Filter.atTop, 0 ≤ μ x := by
    filter_upwards [hRealization] with x hx'
    obtain ⟨z₀, hz₀, -⟩ := hMin2 x
    rw [← hz₀]
    exact hx' _ z₀.2
  have h := nonneg_of_eventually_nonneg_root hMuEq4.continuousOn
    (fun x _ => hPc.continuousAt) hP0 hRoot5 hDerivAux5 hx
  obtain ⟨-, -, hMinpolyEq3⟩ := hMin2 x
  exact h.trans (hMinpolyEq3 ⟨z, hz⟩)

theorem eval_torus_elimination_polynomial {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (j : S) :
    (torusEliminationPolynomial D₀ c e).eval j =
      ((polyCharPoly (laurentReductionMatrix D₀ (fun i => (c i).eval j) e)).coeff
        (polyCharPoly (laurentReductionMatrix D₀ c e)).natDegree).coeff
          (polyCharPoly (laurentReductionMatrix D₀ c e)).leadingCoeff.natTrailingDegree := by
  have h := map_laurent_reduction_matrix (evalRingHom j) D₀ c e
  simp only [coe_evalRingHom] at h
  rw [← h, poly_char_poly_map, coeff_map, coe_mapRingHom, coeff_map, coe_evalRingHom]
  rfl

end ArithmeticCore.Roth2.Positivity2
