/- Reading edition
Expresses the derivative of the image of a regular series under a field-valued algebra
homomorphism using free coordinate derivatives and images of formal partial derivatives.
-/

module
public import P.Consequences.R.RegularityOfFormalPartialDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

private def regularCoordinate {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F) (i : ι) :
    regularSubalgebra x w :=
  ⟨w i, isRegularAt_coordinate i⟩

private theorem coe_aeval_regularCoordinate {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (P : MvPolynomial ι F) :
    ((aeval (regularCoordinate x w) P : regularSubalgebra x w) : MvPowerSeries T F) = aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [h, regularCoordinate]

private theorem derivation_alg_hom_eq_sum_pderiv {σ R B : Type} [Fintype σ] [CommRing R] [CommRing B]
    [Algebra R B] (φ : MvPolynomial σ R →ₐ[R] B) (d : Derivation R B B) (P : MvPolynomial σ R) :
    d (φ P) = ∑ l, φ (MvPolynomial.pderiv l P) * d (φ (X l)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n h =>
    have hX : ∑ l, φ p * φ (MvPolynomial.pderiv l (X n)) * d (φ (X l)) = φ p * d (φ (X n)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro l _ hl
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hl)]
      · simp
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      hX]
    rw [h, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem derivation_map_regular_fraction {ι F L : Type} [Fintype ι] [Field F] [Field L]
    [Algebra F L] {T : Finset ι} {polys5 : ι → MvPolynomial ι ℤ} {x : ι → F}
    (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) {w : ι → MvPowerSeries T F}
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0)
    (ψ : regularSubalgebra x w →ₐ[F] L) (D : Derivation F L L) (f : regularSubalgebra x w) :
    D (ψ f) = ∑ t : T, D (ψ ⟨w t, isRegularAt_coordinate (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        (mem_regular_subalgebra_iff.mp f.2).pderiv2 hx hw0 hShiftX3 hw t⟩ := by
  classical
  let b : ι → regularSubalgebra x w := regularCoordinate x w
  have hb : ∀ P : MvPolynomial ι F,
      ((aeval b P : regularSubalgebra x w) : MvPowerSeries T F) = aeval w P :=
    coe_aeval_regularCoordinate
  let pd : T → regularSubalgebra x w → regularSubalgebra x w := fun t g =>
    ⟨MvPowerSeries.pderiv t (g : MvPowerSeries T F),
      (mem_regular_subalgebra_iff.mp g.2).pderiv2 hx hw0 hShiftX3 hw t⟩
  have hpd : ∀ t g, ((pd t g : regularSubalgebra x w) : MvPowerSeries T F) =
      MvPowerSeries.pderiv t (g : MvPowerSeries T F) := fun _ _ => rfl
  let δ : regularSubalgebra x w → L := fun g => ∑ t : T, D (ψ (b t)) * ψ (pd t g)
  change D (ψ f) = δ f
  have hChainRuleMap : ∀ P : MvPolynomial ι F,
      D (ψ (aeval b P)) = ∑ l, ψ (aeval b (MvPolynomial.pderiv l P)) * D (ψ (b l)) := by
    intro P
    simpa using derivation_alg_hom_eq_sum_pderiv (ψ.comp (aeval b)) D P
  have hChainRule : ∀ t (P : MvPolynomial ι F),
      pd t (aeval b P) = ∑ l, aeval b (MvPolynomial.pderiv l P) * pd t (b l) := by
    intro t P
    apply Subtype.ext
    rw [hpd, hb, derivation_alg_hom_eq_sum_pderiv (aeval w) (MvPowerSeries.pderiv t) P]
    push_cast [hb, hpd]
    simp [b, regularCoordinate]
  let mappedPolynomials : ι → MvPolynomial ι F := fun i => MvPolynomial.map (algebraMap ℤ F) (polys5 i)
  have hρ : ∀ i ∉ T, aeval b (mappedPolynomials i) = 0 := by
    intro i hi
    apply Subtype.ext
    rw [hb, ZeroMemClass.coe_zero]
    exact (MvPolynomial.aeval_map_algebraMap F w (polys5 i)).trans (hw i hi)
  have hRealization : ∀ q : MvPolynomial ι ℤ,
      eval x (MvPolynomial.map (algebraMap ℤ F) q) = aeval x q := by
    intro q
    rw [eval_map, aeval_def]
  have hc : ∀ P : MvPolynomial ι F, MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
    intro P
    simpa using
      constant_coeff_mul_eval_eq (x := x) hw0 (f := aeval w P) (G := P) (H := 1)
        (by simp)
  have hNonzero : ∀ g : regularSubalgebra x w,
      MvPowerSeries.constantCoeff (g : MvPowerSeries T F) ≠ 0 → ψ g ≠ 0 := by
    intro g hg h0
    have hi : IsRegularFraction x w (g : MvPowerSeries T F)⁻¹ := IsRegularFraction.inv2 hw0 g.2 hg
    have h1 : g * ⟨_, hi⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hg)
    have h2 := congrArg ψ h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  have hPdZero : ∀ t, pd t 0 = 0 := fun t => Subtype.ext (by simp [hpd])
  have hPdBasis : ∀ t s : T, pd t (b s) = if s = t then 1 else 0 := by
    intro t s
    apply Subtype.ext
    rw [hpd]
    simp only [b, regularCoordinate]
    rw [hShiftX3 s, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [MvPowerSeries.pderiv_X_of_ne h]
  have hJacobian3 : (Matrix.of fun i l : ι => if i ∈ T then (if i = l then (1 : F) else 0) else
      eval x (MvPolynomial.pderiv l (mappedPolynomials i))).det ≠ 0 := by
    intro h
    obtain ⟨v, hWitness, hMove⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hWitness
    refine hx.2 v (fun l hl => ?_) (fun i hi => ?_)
    · simpa [Matrix.mulVec, dotProduct, hl] using congrFun hMove l
    · have := congrFun hMove i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply, mappedPolynomials,
        MvPolynomial.pderiv_map, hRealization] at this
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hDerivGenerators : ∀ l, D (ψ (b l)) = δ (b l) := by
    let v : ι → L := fun l => D (ψ (b l)) - δ (b l)
    suffices hWitness : v = 0 from fun l => sub_eq_zero.mp (congrFun hWitness l)
    let M : Matrix ι ι (regularSubalgebra x w) := Matrix.of fun i l =>
      if i ∈ T then (if i = l then 1 else 0) else aeval b (MvPolynomial.pderiv l (mappedPolynomials i))
    have hM : MvPowerSeries.constantCoeff ((M.det : regularSubalgebra x w) : MvPowerSeries T F)
        ≠ 0 := by
      have e := RingHom.map_det
        (MvPowerSeries.constantCoeff.comp (regularSubalgebra x w).val.toRingHom) M
      rw [RingHom.comp_apply] at e
      convert hJacobian3 using 2
      rw [show ((M.det : regularSubalgebra x w) : MvPowerSeries T F) =
        (regularSubalgebra x w).val.toRingHom M.det from rfl, e]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, RingHom.comp_apply]
      split_ifs
      · simp
      · simp
      · exact (congrArg MvPowerSeries.constantCoeff (hb _)).trans (hc _)
    have hDetAux4 : (M.map ψ).det ≠ 0 := by
      rw [show M.map ψ = (ψ : regularSubalgebra x w →+* L).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact hNonzero _ hM
    by_contra hWitness
    apply hDetAux4
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hWitness, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, M, Pi.zero_apply]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, apply_ite ψ, map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp only [v, δ, sub_eq_zero]
      obtain ⟨s, rfl⟩ : ∃ s : T, (s : ι) = i := ⟨⟨i, hi⟩, rfl⟩
      rw [Finset.sum_eq_single s]
      · simp [hPdBasis]
      · intro t _ ht
        simp [hPdBasis, Ne.symm ht]
      · simp
    · simp only [hi, ite_false]
      have e1 : ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mappedPolynomials i))) * D (ψ (b l)) = 0 := by
        rw [← hChainRuleMap, hρ i hi, map_zero, map_zero]
      have e2 : ∀ t, ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mappedPolynomials i))) * ψ (pd t (b l)) = 0 := by
        intro t
        have := congrArg ψ (hChainRule t (mappedPolynomials i))
        rw [hρ i hi, hPdZero, map_zero, map_sum] at this
        simpa [map_mul] using this.symm
      calc ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mappedPolynomials i))) * v l
          = ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mappedPolynomials i))) * D (ψ (b l)) -
              ∑ t : T, D (ψ (b t)) *
                ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mappedPolynomials i))) * ψ (pd t (b l)) := by
            simp only [v, δ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [e1, e2]
  have hDerivAeval3 : ∀ P : MvPolynomial ι F, D (ψ (aeval b P)) = δ (aeval b P) := by
    intro P
    rw [hChainRuleMap]
    change _ = ∑ t : T, D (ψ (b t)) * ψ (pd t (aeval b P))
    simp only [hChainRule, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hDerivGenerators l]
    simp only [δ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hDeltaMul6 : ∀ g h : regularSubalgebra x w, δ (g * h) = ψ g * δ h + ψ h * δ g := by
    intro g h
    have hPdMul : ∀ t, pd t (g * h) = g * pd t h + h * pd t g := fun t => Subtype.ext (by
      simp only [hpd, Subalgebra.coe_add, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul])
    simp only [δ, hPdMul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨G, H, hH, hFractionEq⟩ := mem_regular_subalgebra_iff.mp f.2
  have hS : f * aeval b H = aeval b G :=
    Subtype.ext (by rw [Subalgebra.coe_mul, hb, hb]; exact hFractionEq)
  have h1 := congrArg (fun g => D (ψ g)) hS
  have h2 := congrArg δ hS
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, hDerivAeval3] at h1
  rw [hDeltaMul6, ← hDerivAeval3] at h2
  have key : ψ (aeval b H) * D (ψ f) = ψ (aeval b H) * δ f := by
    linear_combination h1 - h2 + ψ f * hDerivAeval3 H
  exact mul_left_cancel₀ (hNonzero _ (by rw [hb, hc]; exact hH)) key

end ArithmeticResults.GeneratedCotangent2
