/- Reading edition
Constructs local holomorphic branches of minimal polynomial relations and identifies
derivatives of rational functions along these branches with their Kähler differential
coefficients.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace complex_branches_of_jacobian

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def evalBivariate6 (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def evalBivariateComplex (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def ModelValuationProperties (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem comp_eval_bivariate (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (evalBivariate6 t y) = evalBivariateComplex σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [evalBivariate6, evalBivariateComplex, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [evalBivariate6, evalBivariateComplex]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hSizeBound8, c1, h1, e1⟩ := hp
    obtain ⟨hVolumeBound, c2, h2, e2⟩ := hq
    refine ⟨C c2 * hSizeBound8 + C c1 * hVolumeBound, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem exists_nonzero_bivariate_relation2 (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ evalBivariate6 t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have hRealization : evalBivariate6 t w R = 0 := by
    have : evalBivariate6 t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, hRealization, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem exists_bivariate_relation_min_nat_degree (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ evalBivariate6 t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → evalBivariate6 t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, hRBound, hR, -⟩ := exists_nonzero_bivariate_relation2 t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ evalBivariate6 t y h = 0 ∧ h.natDegree = n := ⟨_, R, hRBound, hR, rfl⟩
  obtain ⟨Q, hQNonneg, hQ, hQAux6⟩ := Nat.find_spec hex
  exact ⟨Q, hQNonneg, hQ, fun h h0 he => hQAux6 ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem derivative_ne_zero_of_minimal_relation [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (hQNonneg : Q ≠ 0)
    (hQ : evalBivariate6 t y Q = 0) (hMin2 : ∀ h : F[X][X], h ≠ 0 → evalBivariate6 t y h = 0 → Q.natDegree ≤ h.natDegree) :
    evalBivariate6 t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ hQNonneg
    apply ht
    refine ⟨Q.coeff 0, fun h => hQNonneg (by rw [h, C_0]), ?_⟩
    simpa [evalBivariate6, aeval_def] using hQ
  have hdNonneg : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (hMin2 _ hdNonneg hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (hQNonneg : Q ≠ 0) (hQ : evalBivariate6 t y Q = 0)
    (hMin2 : ∀ h : F[X][X], h ≠ 0 → evalBivariate6 t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : ModelValuationProperties σ z) (hPowNonnegQ : evalBivariateComplex σ z w Q = 0) (h : F[X][X]) (he : evalBivariate6 t y h = 0) :
    evalBivariateComplex σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := hMin2 h h0 he
  set k := h.natDegree - Q.natDegree
  have hLogQ4 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQNonneg
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using hLogQ4) h0
  have hqPos2 : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) hQNonneg
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using hLogQ4) h0, natDegree_C, zero_add, hn]
  have hqBound : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) hQNonneg,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have hdeg : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree hqPos2, hpd, hqBound]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : evalBivariate6 t y (p - q) = 0 := by simp [p, q, he, hQ]
  have hSubZero : evalBivariateComplex σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ hdeg) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, hPowNonnegQ, mul_zero, sub_zero] at hSubZero
  rcases mul_eq_zero.1 hSubZero with h2 | h2
  · exact absurd (hz _ (by simpa [evalBivariateComplex] using h2)) hLogQ4
  · exact h2

theorem eval_zero_of_complex_eval_zero (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (hQNonneg : Q ≠ 0) (hQ : evalBivariate6 t y Q = 0)
    (hMin2 : ∀ h : F[X][X], h ≠ 0 → evalBivariate6 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : ModelValuationProperties σ z) (hPowNonnegQ : evalBivariateComplex σ z w Q = 0) (h : F[X][X]) (he :
        evalBivariateComplex σ z w h = 0) :
    evalBivariate6 t y h = 0 := by
  by_contra hNonzero
  obtain ⟨R, -, hR, hRBound⟩ := exists_nonzero_bivariate_relation2 t (evalBivariate6 t y h) (hint _)
  have h1 : evalBivariate6 t y (R.comp h) = 0 := by
    simp only [evalBivariate6, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q hQNonneg hQ hMin2 z w hz hPowNonnegQ _ h1
  simp only [evalBivariateComplex, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact hRBound hNonzero (hz _ h2)

end complex_branches_of_jacobian

namespace complex_branches_of_jacobian

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_extension_of_eval_kernel_eq (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (hKer : ∀ h, evalBivariate6 t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (evalBivariate6 t y) = ρ := by
  classical
  set f := (evalBivariate6 (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let quotientMap3 : (evalBivariate6 (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (hKer h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have hLiftMap2 : ∀ h, quotientMap3 (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective quotientMap3 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [hLiftMap2] at ha
    exact Subtype.ext (by simpa [f] using (hKer h).2 ha)
  have : IsFractionRing (evalBivariate6 (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have hWitness : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hWitness
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (evalBivariate6 (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [evalBivariate6]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [evalBivariate6]⟩
      | algebraMap r => exact ⟨C (C r), by simp [evalBivariate6]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (evalBivariate6 t y h) = ρ h
  rw [← hLiftMap2, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem countable_polynomial [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem countable_nongeneric_complex_points [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ ModelValuationProperties σ z}.Countable := by
  have hsub : {z : ℂ | ¬ ModelValuationProperties σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, ModelValuationProperties, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := countable_polynomial (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem dense_generic_complex_points [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | ModelValuationProperties σ z} := by
  have := (countable_nongeneric_complex_points σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem transcendental_image (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : ModelValuationProperties σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end complex_branches_of_jacobian


namespace complex_branches_of_jacobian

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def evalBivariateAtPair (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := evalBivariateComplex σ v.1 v.2 Q

theorem eval_bivariate_at_pair_eq_sum (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    evalBivariateAtPair σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [evalBivariateAtPair, evalBivariateComplex, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem contDiff_bivariate_eval (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (evalBivariateAtPair σ Q) := by
  have e : evalBivariateAtPair σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (eval_bivariate_at_pair_eq_sum σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem differentiableOn_eval_graph (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => evalBivariateComplex σ z (g z) h) U :=
  ((contDiff_bivariate_eval σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem exists_unique_local_holomorphic_branch (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : evalBivariateComplex σ z₀ w₀ Q = 0)
    (hd : evalBivariateComplex σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ evalBivariateComplex σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, evalBivariateComplex σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (evalBivariateAtPair σ Q) (z₀, w₀) := (contDiff_bivariate_eval σ Q 1).contDiffAt
  have dominanceTransferBound : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hSlice : HasDerivAt (fun w => evalBivariateAtPair σ Q (z₀, w)) (evalBivariateComplex σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [evalBivariateAtPair, evalBivariateComplex, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (evalBivariateAtPair σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => evalBivariateAtPair σ Q (z₀, w))
        (fderiv ℂ (evalBivariateAtPair σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((contDiff_bivariate_eval σ Q 1).differentiable dominanceTransferBound) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique hSlice.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction dominanceTransferBound hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction dominanceTransferBound hinv
  have hGrowthLe3 : g z₀ = w₀ := cdf.implicitFunction_apply_self dominanceTransferBound hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction dominanceTransferBound hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction dominanceTransferBound hinv).continuousAt
  have hpu : evalBivariateAtPair σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (hGrowthLe3 ▸ hw₁))
  obtain ⟨U, hUSub, hU, hzMem⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, hzMem, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (hUSub hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(hUSub hz).2, ?_⟩
    have := (hsub ⟨(hUSub hz).1.1, (hUSub hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : evalBivariateAtPair σ Q (z, g z) = evalBivariateAtPair σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(hUSub hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : evalBivariateAtPair σ Q (z, w) = evalBivariateAtPair σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end complex_branches_of_jacobian

namespace complex_branches_of_jacobian

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem relation_vanishes_on_branch [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (hQNonneg : Q ≠ 0)
    (hQ : evalBivariate6 t y Q = 0)
    (hMin2 : ∀ h : F[X][X], h ≠ 0 → evalBivariate6 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hUnitEval : ∀ z ∈ U, evalBivariateComplex σ z (g z) Q = 0) (h : F[X][X]) (he : evalBivariate6 t y h = 0) :
    ∀ z ∈ U, evalBivariateComplex σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | ModelValuationProperties σ z}) (t := U)
    (f := fun z => evalBivariateComplex σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q hQNonneg hQ hMin2 z (g z) hz.2 (hUnitEval z hz.1) h he)
    (differentiableOn_eval_graph σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((dense_generic_complex_points σ).open_subset_closure_inter hU)

theorem exists_eq_div_eval_bivariate (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], evalBivariate6 t y p.2 ≠ 0 ∧ v = evalBivariate6 t y p.1 / evalBivariate6 t y p.2 := by
  have hWitness : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hWitness
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (evalBivariate6 (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [evalBivariate6]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [evalBivariate6]⟩
    | algebraMap r => exact ⟨C (C r), by simp [evalBivariate6]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem deriv_branch_eq_differential_coeff (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hKer : ∀ h, evalBivariate6 t y h = 0 → ∀ z ∈ U, evalBivariateComplex σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (hCharpolyRoot : χ t ∈ U) (hChiValue : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : evalBivariate6 t y b ≠ 0) (hu : u = evalBivariate6 t y a / evalBivariate6 t y b) :
    χ d = deriv (fun z => evalBivariateComplex σ z (g z) a / evalBivariateComplex σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have hVal2 : ∀ h, evalBivariateComplex σ z₁ (g z₁) h = χ (evalBivariate6 t y h) := by
    intro h
    rw [← hChiValue, ← comp_eval_bivariate σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => evalBivariateComplex σ z (g z) h) z₁ := fun h =>
    (differentiableOn_eval_graph σ h g U hg).differentiableAt (hU.mem_nhds hCharpolyRoot)
  have hNonzero : ∀ b, evalBivariate6 t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, evalBivariateComplex σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [hVal2]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using exists_eq_div_eval_bivariate t y hadj
  let φ : K → ℂ → ℂ := fun v z => evalBivariateComplex σ z (g z) (r v).1 / evalBivariateComplex σ z (g z) (r v).2
  have hGerm3 : ∀ v a b, evalBivariate6 t y b ≠ 0 → v = evalBivariate6 t y a / evalBivariate6 t y b →
      φ v =ᶠ[𝓝 z₁] fun z => evalBivariateComplex σ z (g z) a / evalBivariateComplex σ z (g z) b := by
    intro v a b hb hWitness
    have hk : evalBivariate6 t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : evalBivariate6 t y a / evalBivariate6 t y b = evalBivariate6 t y (r v).1 / evalBivariate6 t y (r v).2 := by
        rw [← hWitness]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds hCharpolyRoot, hNonzero _ (hr0 v), hNonzero _ hb] with z hz h1 h2
    have := hKer _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show evalBivariateComplex σ z (g z) (r v).1 / evalBivariateComplex σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, evalBivariate6 t y b ≠ 0 → v = evalBivariate6 t y a / evalBivariate6 t y b →
      deriv (φ v) z₁ = deriv (fun z => evalBivariateComplex σ z (g z) a / evalBivariateComplex σ z (g z) b) z₁ :=
    fun v a b hb hWitness => (hGerm3 v a b hb hWitness).deriv_eq
  have hqAux : ∀ a b, evalBivariate6 t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => evalBivariateComplex σ z (g z) a / evalBivariateComplex σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [hVal2]; exact (_root_.map_ne_zero χ).2 hb)
  have hPhiEval7 : ∀ v, φ v z₁ = χ v := by
    intro v
    show evalBivariateComplex σ z₁ (g z₁) (r v).1 / evalBivariateComplex σ z₁ (g z₁) (r v).2 = χ v
    rw [hVal2, hVal2, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let derivAt2 : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = evalBivariate6 t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            evalBivariate6 t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (hqAux _ _ hb1) (hqAux _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hNonzero _ hb1, hNonzero _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = evalBivariate6 t y (C (C c) * (r v).1) / evalBivariate6 t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [evalBivariate6]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => evalBivariateComplex σ z (g z) (C (C c) * (r v).1) / evalBivariateComplex σ z (g z) (r v).2) =
            fun z => σ c * (evalBivariateComplex σ z (g z) (r v).1 / evalBivariateComplex σ z (g z) (r v).2) := by
          funext z
          simp [evalBivariateComplex, mul_div_assoc]
        rw [this, deriv_const_mul _ (hqAux _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' derivAt2 (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = evalBivariate6 t y ((r v1).1 * (r v2).1) / evalBivariate6 t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => evalBivariateComplex σ z (g z) ((r v1).1 * (r v2).1) / evalBivariateComplex σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := hqAux _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := hqAux _ _ hb2
    rw [this, deriv_mul d1 d2, hPhiEval7, hPhiEval7]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have hDNe : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [evalBivariate6])]
    simp [evalBivariateComplex]
  have hEst : D' u = deriv (fun z => evalBivariateComplex σ z (g z) a / evalBivariateComplex σ z (g z) b) z₁ := hδ u a b hb hu
  rw [hDNe, hEst] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end complex_branches_of_jacobian

theorem complex_branches_of_jacobian : ComplexBranchesOfJacobian := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have hCount : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold IsFunctionField2 at hK'
      exact (G.toCurveArithmeticPrerequisites.hExtension12 F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, hQNonneg, hQ, hMin2⟩ := complex_branches_of_jacobian.exists_bivariate_relation_min_nat_degree t y (hint y)
  have hEventuallyLower : ∀ χ : embeddingsOver K σ, ∀ h,
      complex_branches_of_jacobian.evalBivariateComplex σ (χ.1 t) (χ.1 y) h =
          χ.1 (complex_branches_of_jacobian.evalBivariate6 t y h) := by
    intro χ h
    rw [← complex_branches_of_jacobian.comp_eval_bivariate σ χ.1 χ.2 t y]
    rfl
  have h0 : complex_branches_of_jacobian.evalBivariateComplex σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [hEventuallyLower, hQ, map_zero]
  have hd : complex_branches_of_jacobian.evalBivariateComplex σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [hEventuallyLower]
    exact (_root_.map_ne_zero _).2 (complex_branches_of_jacobian.derivative_ne_zero_of_minimal_relation t y ht Q hQNonneg hQ hMin2)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    complex_branches_of_jacobian.exists_unique_local_holomorphic_branch σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have hKer := complex_branches_of_jacobian.relation_vanishes_on_branch σ t y Q hQNonneg hQ hMin2 U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := complex_branches_of_jacobian.exists_eq_div_eval_bivariate t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : embeddingsOver K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [hEventuallyLower, hQ, map_zero])
  have hBounded3 := complex_branches_of_jacobian.differentiableOn_eval_graph σ b g U₀ hg
  set U := U₀ ∩ (fun z => complex_branches_of_jacobian.evalBivariateComplex σ z (g z) b) ⁻¹' {0}ᶜ with hUDef2
  refine ⟨U, V, fun z => complex_branches_of_jacobian.evalBivariateComplex σ z (g z) a /
      complex_branches_of_jacobian.evalBivariateComplex σ z (g z) b,
    hBounded3.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show complex_branches_of_jacobian.evalBivariateComplex σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, hEventuallyLower]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((complex_branches_of_jacobian.differentiableOn_eval_graph σ a g U₀ hg).mono Set.inter_subset_left).div
      (hBounded3.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, complex_branches_of_jacobian.deriv_branch_eq_differential_coeff σ t y hadj U₀ hU₀ g hg hKer χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = complex_branches_of_jacobian.evalBivariateComplex σ (χ.1 t) (g (χ.1 t)) a /
      complex_branches_of_jacobian.evalBivariateComplex σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, hEventuallyLower, hEventuallyLower, ← map_div₀, ← hu]
  · intro z hz hgen
    have hzSpec3 := hgU z hz.1
    obtain ⟨χ, hχ⟩ := complex_branches_of_jacobian.exists_extension_of_eval_kernel_eq t y hadj
        (complex_branches_of_jacobian.evalBivariateComplex σ z (g z)) fun h =>
      ⟨complex_branches_of_jacobian.kernel σ t y Q hQNonneg hQ hMin2 z (g z) hgen hzSpec3.2 h,
        complex_branches_of_jacobian.eval_zero_of_complex_eval_zero σ t y Q hQNonneg hQ hMin2 hint z (g z) hgen hzSpec3.2 h⟩
    have happ : ∀ h, χ (complex_branches_of_jacobian.evalBivariate6 t y h) =
        complex_branches_of_jacobian.evalBivariateComplex σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [complex_branches_of_jacobian.evalBivariate6, complex_branches_of_jacobian.evalBivariateComplex,
          Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [complex_branches_of_jacobian.evalBivariate6, complex_branches_of_jacobian.evalBivariateComplex] using this
    · have := happ Polynomial.X
      simp only [complex_branches_of_jacobian.evalBivariate6, complex_branches_of_jacobian.evalBivariateComplex,
          Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact hzSpec3.1

end ArithmeticCore.SmoothCurveData
