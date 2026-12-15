/- Reading edition
Characterizes valuative domination by monic relations with homogeneous coefficients for
finite nonempty families, using polynomial substitution and valuation bounds.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {κ ι : Type}

theorem Dominates2.trans {g : κ → K} {g' : ι → K} {f : K} (h : ∀ j, Dominates2 k g' (g j))
    (hf : Dominates2 k g f) :
    Dominates2 k g' f := by
  intro O hO
  rcases hf O hO with ⟨j, hj⟩
  exact (h j O hO).imp fun _ hi => hj.trans hi

theorem Dominates2.mul_left2 {g : κ → K} {f : K} (c : K) (hf : Dominates2 k g f) :
    Dominates2 k (fun j => c * g j) (c * f) := by
  intro O hO
  refine (hf O hO).imp fun j hj => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul_right hj _

namespace HomogeneousRelations

noncomputable def subst (g : κ → K) : MvPolynomial κ k →+* Polynomial K :=
  eval₂Hom ((Polynomial.C).comp (algebraMap k K)) fun j => Polynomial.C (g j) * Polynomial.X

theorem coeff_subst_eq_aeval_homogeneousComponent (g : κ → K) (P : MvPolynomial κ k) (m : ℕ) :
    (subst g P).coeff m = aeval g (homogeneousComponent m P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hs : (monomial s c).IsHomogeneous (∑ i ∈ s.support, s i) := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem hs]
    simp only [subst, coe_eval₂Hom, eval₂_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow, ← map_prod, RingHom.comp_apply, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1
    · simp [aeval_monomial, Finsupp.prod]
    · simp
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

theorem coeff_subst_mul_C_X_pow (g : κ → K) (P : MvPolynomial κ k) (f : K) {r d : ℕ} (hr : r ≤ d) :
    (subst g P * (Polynomial.C f * Polynomial.X) ^ r).coeff d =
      aeval g (homogeneousComponent (d - r) P) * f ^ r := by
  rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_C, coeff_subst_eq_aeval_homogeneousComponent]
  simp only [hr, ↓reduceIte]

end HomogeneousRelations

theorem Dominates2.exists_homogeneous_monic_relation2 {g : κ → K} {f : K} (hf : Dominates2 k g f) :
    ∃ (d : ℕ) (H : ℕ → MvPolynomial κ k), 0 < d ∧ (∀ r, (H r).IsHomogeneous (d - r)) ∧
      f ^ d + ∑ r ∈ Finset.range d, aeval g (H r) * f ^ r = 0 := by
  classical
  let ι : Polynomial K →+* FractionRing (Polynomial K) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let φ : MvPolynomial κ k →+* FractionRing (Polynomial K) := ι.comp (HomogeneousRelations.subst g)
  let s : Set (FractionRing (Polynomial K)) :=
    Set.range (fun j => ι (Polynomial.C (g j) * Polynomial.X)) ∪
    Set.range (fun a : k => ι (Polynomial.C (algebraMap k K a)))
  let x := ι (Polynomial.C f * Polynomial.X)
  have hx : x ∈ (integralClosure (Subring.closure s) (FractionRing (Polynomial K))).toSubring := by
    rw [← iInf_valuationSubring_superset]
    refine Subring.mem_iInf.2 fun V => ?_
    let O : ValuationSubring K := V.1.comap (ι.comp Polynomial.C)
    have hO : ∀ a : k, algebraMap k K a ∈ O :=
      fun a => ValuationSubring.mem_comap.2 (V.2 (Or.inr ⟨a, rfl⟩))
    obtain ⟨j, hj⟩ := hf O hO
    obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).1 hj
    have ha' : ι (Polynomial.C (a : K)) ∈ V.1 := ValuationSubring.mem_comap.1 a.2
    have hg : ι (Polynomial.C (g j) * Polynomial.X) ∈ V.1 := V.2 (Or.inl ⟨j, rfl⟩)
    have hxa : x = ι (Polynomial.C (a : K)) * ι (Polynomial.C (g j) * Polynomial.X) := by
      simp only [x, ← map_mul, ← mul_assoc, ← ha]
    rw [hxa]
    exact V.1.mul_mem _ _ ha' hg
  have hClosed4 : Subring.closure s ≤ φ.range := by
    rw [Subring.closure_le]
    rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨MvPolynomial.X j, by simp [φ, HomogeneousRelations.subst]⟩
    · exact ⟨MvPolynomial.C a, by simp [φ, HomogeneousRelations.subst]⟩
  obtain ⟨p, hpPow, hp⟩ : IsIntegral (Subring.closure s) x := hx
  choose Q hQ using fun r => hClosed4 (p.coeff r).2
  set d := p.natDegree with hd
  refine ⟨d, fun r => homogeneousComponent (d - r) (Q r), ?_,
    fun r => homogeneousComponent_isHomogeneous _ _, ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [(Polynomial.Monic.natDegree_eq_zero hpPow).1 h0, Polynomial.eval₂_one] at hp
    exact one_ne_zero hp
  · have key : (Polynomial.C f * Polynomial.X) ^ d + ∑ r ∈ Finset.range d,
        HomogeneousRelations.subst g (Q r) * (Polynomial.C f * Polynomial.X) ^ r = 0 := by
      apply hι
      rw [Polynomial.Monic.as_sum hpPow] at hp
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul,
        Polynomial.eval₂_C] at hp
      rw [map_zero, map_add, map_sum, ← hp, map_pow]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow]
      change φ (Q r) * x ^ r = _
      rw [hQ r]
      rfl
    have hc := congrArg (fun q => Polynomial.coeff q d) key
    simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_congr rfl fun r hr => HomogeneousRelations.coeff_subst_mul_C_X_pow g (Q r) f
      (Finset.mem_range.1 hr).le, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow] at hc
    simpa using hc

namespace HomogeneousRelations

theorem valuation_aeval_homogeneous_le (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) {g : κ → K}
    {ρ : O.ValueGroup} (hg : ∀ i, O.valuation (g i) ≤ ρ) {P : MvPolynomial κ k} {m : ℕ}
    (hP : P.IsHomogeneous m) : O.valuation (aeval g P) ≤ ρ ^ m := by
  classical
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  calc O.valuation (algebraMap k K (P.coeff s)) * ∏ i ∈ s.support, O.valuation (g i ^ s i)
      ≤ 1 * ∏ i ∈ s.support, ρ ^ s i := by
        gcongr with i hi
        · exact (O.valuation_le_one_iff _).2 (hO _)
        · exact fun _ _ => zero_le
        · rw [map_pow]; exact pow_le_pow_left' (hg i) _
    _ = _ := one_mul _

end HomogeneousRelations

theorem Dominates2.of_monic_homogeneous_relation [Finite κ] [Nonempty κ] {g : κ → K} {f : K} {d : ℕ}
    (H : ℕ → MvPolynomial κ k)
    (hH : ∀ r < d, (H r).IsHomogeneous (d - r))
    (h : f ^ d + ∑ r ∈ Finset.range d, aeval g (H r) * f ^ r = 0) : Dominates2 k g f := by
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => O.valuation (g i)
  refine ⟨j, not_lt.1 fun hlt => ?_⟩
  have hfNeZero2 : O.valuation f ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hPointwise : ∀ r ∈ Finset.range d, O.valuation (aeval g (H r) * f ^ r) < O.valuation f ^ d := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [map_mul, map_pow]
    calc O.valuation (aeval g (H r)) * O.valuation f ^ r
        ≤ O.valuation (g j) ^ (d - r) * O.valuation f ^ r := by
          gcongr
          exact HomogeneousRelations.valuation_aeval_homogeneous_le O hO hj (hH r hr)
      _ < O.valuation f ^ (d - r) * O.valuation f ^ r := by
          refine mul_lt_mul_of_pos_right ?_ (pow_pos (zero_lt_iff.2 hfNeZero2) r)
          exact pow_lt_pow_left₀ hlt zero_le (Nat.sub_ne_zero_of_lt hr)
      _ = O.valuation f ^ d := by rw [← pow_add, Nat.sub_add_cancel hr.le]
  have hsum : O.valuation (∑ r ∈ Finset.range d, aeval g (H r) * f ^ r) < O.valuation (f ^ d) := by
    rw [map_pow]; exact Valuation.map_sum_lt O.valuation (pow_ne_zero d hfNeZero2) hPointwise
  have := Valuation.map_add_eq_of_lt_left O.valuation hsum
  rw [h, map_zero, map_pow] at this
  exact pow_ne_zero d hfNeZero2 this.symm

end ArithmeticCore.Hyperbolic2
