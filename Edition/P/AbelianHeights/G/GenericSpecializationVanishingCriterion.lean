/- Reading edition
Embeds multivariate polynomials into a univariate polynomial ring over an algebraically
closed field to prove a vanishing criterion under variable, degree, and discriminant
hypotheses.
-/

module
public import P.AbelianHeights.P.PolynomialEliminationInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev OtherVariablesAlgebraicClosure (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def genericCoefficientEmbedding (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* OtherVariablesAlgebraicClosure y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (OtherVariablesAlgebraicClosure y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma generic_coefficient_embedding_injective (y : ι) :
    Function.Injective (genericCoefficientEmbedding (K := K) y) := by
  unfold genericCoefficientEmbedding
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (OtherVariablesAlgebraicClosure y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def genericScalarEmbedding (y : ι) : K →+* OtherVariablesAlgebraicClosure y K :=
  (genericCoefficientEmbedding y).comp C

private def genericUnivariate (y : ι) : MvPolynomial ι K →+* Polynomial (OtherVariablesAlgebraicClosure y K) :=
  (Polynomial.mapRingHom (genericCoefficientEmbedding y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma generic_univariate_injective (y : ι) : Function.Injective (genericUnivariate (K := K) y) :=
  (Polynomial.map_injective _ (generic_coefficient_embedding_injective y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma generic_univariate_nat_degree_le (y : ι) (p : MvPolynomial ι K) :
    (genericUnivariate y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma generic_univariate_X_self (y : ι) :
    genericUnivariate y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [genericUnivariate, optionEquivLeft_X_none]

private lemma generic_univariate_X_ne {y v : ι} (h : v ≠ y) :
    genericUnivariate y (X v : MvPolynomial ι K) = Polynomial.C (genericCoefficientEmbedding y (X ⟨v, h⟩)) := by
  simp [genericUnivariate, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma generic_univariate_C (y : ι) (a : K) :
    genericUnivariate y (C a : MvPolynomial ι K) = Polynomial.C (genericScalarEmbedding y a) := by
  simp [genericUnivariate, genericScalarEmbedding, optionEquivLeft_C]

private def specializeVariable (y : ι) (ρ : OtherVariablesAlgebraicClosure y K) (v : ι) : OtherVariablesAlgebraicClosure y K :=
  if h : v = y then ρ else genericCoefficientEmbedding y (X ⟨v, h⟩)

private lemma eval_generic_univariate (y : ι) (ρ : OtherVariablesAlgebraicClosure y K) (p : MvPolynomial ι K) :
    (genericUnivariate y p).eval ρ = eval₂Hom (genericScalarEmbedding y) (specializeVariable y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (genericUnivariate y) =
      eval₂Hom (genericScalarEmbedding y) (specializeVariable y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [generic_univariate_C]
    · intro v
      by_cases h : v = y
      · subst h
        simp [generic_univariate_X_self, specializeVariable]
      · simp [generic_univariate_X_ne h, specializeVariable, h]
  exact RingHom.congr_fun key p

private lemma derivative_generic_univariate (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (genericUnivariate y p) = genericUnivariate y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [generic_univariate_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [generic_univariate_X_self]
      ring
    · simp [generic_univariate_X_ne h, Ne.symm h]
      ring

private lemma eval_generic_ne_zero_of_not_mem_vars (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : OtherVariablesAlgebraicClosure y K) : (genericUnivariate y p).eval ρ ≠ 0 := by
  have h0 : (genericUnivariate y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((generic_univariate_nat_degree_le y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (genericUnivariate (K := K) y)] at hc
  exact hp (generic_univariate_injective y hc)

omit [DecidableEq ι] in
private lemma eval2Hom_eq_of_eq_on_vars {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma aeval_int_eq_eval_hom {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma eval_generic_map_int_cast (y : ι) (x : ι → OtherVariablesAlgebraicClosure y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (genericScalarEmbedding y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (OtherVariablesAlgebraicClosure y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma degree_of_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem eq_zero_of_vanishing_below_degree : reducedRemainderVanishes := by
  intro ι _ V P K _ r hrv hrd hΔ hDeltaNe
  classical
  have hDvdMapNe : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have hIndepVars : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.expTower ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.memSupport
  have hG := P.hEquationEq
  set G := V.eqn ⟨P.expTower, P.memSupport⟩ with hGDef5
  set g := genericUnivariate P.expTower (map (Int.castRingHom K) G) with hgDef
  have hlead := eval_generic_ne_zero_of_not_mem_vars P.expTower (hIndepVars _ P.hLeadingVars)
    (hDvdMapNe _ P.hLeadingDvdDelta)
  have hLeadingDegreeZero : (genericUnivariate P.expTower (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((generic_univariate_nat_degree_le _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hIndepVars _ P.hLeadingVars (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero hLeadingDegreeZero
  have hc0 : (genericUnivariate P.expTower (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have hGNatDeg : g.natDegree = P.degree := by
    rw [hgDef, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      generic_univariate_X_self, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (generic_univariate_nat_degree_le _ _).trans_lt
        ((degree_of_map_le _ _ _).trans_lt P.hRemainderDegree)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hGNatDeg
    exact P.degree_pos.ne hGNatDeg
  have hSquarefree : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (genericUnivariate P.expTower (map (Int.castRingHom K) q)).eval ρ)
      P.derivationLaw
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← derivative_generic_univariate, ← hgDef] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact eval_generic_ne_zero_of_not_mem_vars P.expTower (hIndepVars _ P.hDiscriminantVars)
      (hDvdMapNe _ P.hDiscriminantDvdDelta) ρ hb.symm
  have hRootsNodup : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact hSquarefree t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup hRootsNodup, IsAlgClosed.card_roots_eq_natDegree, hGNatDeg]
  have hTowerEvalZero : ∀ ρ ∈ g.roots.toFinset, (genericUnivariate P.expTower r).eval ρ = 0 := by
    intro ρ hρ
    have hGEvalZero : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := specializeVariable P.expTower ρ with hPoint4
    set ev := eval₂Hom (Int.castRingHom (OtherVariablesAlgebraicClosure P.expTower K)) with homogeneousEvaluation
    let x : ι → OtherVariablesAlgebraicClosure P.expTower K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.expTower then ev pt (P.numerator8 v) / ev pt P.denominator
      else pt v
    have hXEqPt : ∀ v, (v ∉ V.dependent ∨ v = P.expTower) → x v = pt v := by
      intro v hWitness
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [homogeneousEvaluation, ← eval_generic_map_int_cast, ← eval_generic_univariate]
      exact eval_generic_ne_zero_of_not_mem_vars P.expTower (hIndepVars _ P.hDenominatorVars)
        (hDvdMapNe _ P.hDenominatorDvdDelta) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (OtherVariablesAlgebraicClosure P.expTower K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases hCond17 : i = P.expTower
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.expTower, P.memSupport⟩ := Subtype.ext hCond17
        rw [hsub, eval2Hom_eq_of_eq_on_vars _ (g₂ := pt)
          (fun v hWitness => hXEqPt v (P.hEquationVars v hWitness)), ← hGDef5, ← eval_generic_map_int_cast,
          ← eval_generic_univariate, ← hgDef]
        exact hGEvalZero
      · rw [P.dependentEqn ⟨i, hi⟩ hCond17, map_sub, map_mul, eval₂Hom_X',
          eval2Hom_eq_of_eq_on_vars _ (g₂ := pt)
            (fun v hWitness => hXEqPt v (Or.inl (P.hDenominatorVars v hWitness))),
          eval2Hom_eq_of_eq_on_vars _ (g₂ := pt) (p := P.numerator8 i)
            (fun v hWitness => hXEqPt v (P.numeratorVars i hi hCond17 v hWitness))]
        simp only [x, ite_eq_left (And.intro hi hCond17)]
        rw [← homogeneousEvaluation, mul_div_cancel₀ _ hden, sub_self]
    have hr := @hDeltaNe (OtherVariablesAlgebraicClosure P.expTower K) _ (genericScalarEmbedding P.expTower).toAlgebra x
      (fun i => by rw [aeval_int_eq_eval_hom]; exact heq i)
    rw [eval_generic_univariate, ← eval2Hom_eq_of_eq_on_vars _ (fun v hWitness => hXEqPt v (hrv v hWitness))]
    exact hr
  have hEqZero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (genericUnivariate P.expTower r)
    g.roots.toFinset hTowerEvalZero (by rw [hcard]; exact (generic_univariate_nat_degree_le _ r).trans_lt hrd)
  exact generic_univariate_injective P.expTower (hEqZero.trans (map_zero _).symm)

end ArithmeticCore.AbelianHeights2
