/- Reading edition
Shows that a germ of a global section maps to the same function field element through any
stalk, and uses this to derive a homogeneous form not vanishing at a given point off the
support.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField MvPolynomial SmoothProjModel

private lemma aeval_mul_of_homogeneous4 {σ R S : Type} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] {H : MvPolynomial σ R} {e : ℕ} (hH : H.IsHomogeneous e)
    (r : S) (x : σ → S) :
    aeval (fun i => r * x i) H = r ^ e * aeval x H := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have := hH (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']

private lemma germ_top_algebraMap_eq_generic {k : Type} [Field k] (V : SmoothProjModel k) (x : V.X)
    (s : Γ(V.X, ⊤)) :
    algebraMap (V.X.presheaf.stalk x) V.K ((V.X.presheaf.germ ⊤ x trivial).hom s) =
      (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom s := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]
  exact congrArg (fun f => CommRingCat.Hom.hom f s)
    (TopCat.Presheaf.germ_stalkSpecializes V.X.presheaf (U := ⊤) trivial _)

theorem nonvanishing_form_at_point : NonvanishingPointReduction := by
  intro hEvalEq6 k _ _ V D F _ _ _ P y hP hVal2
  obtain ⟨w, a, hw, hWitness, ⟨i₀, hi₀⟩, hy⟩ := hVal2
  obtain ⟨b, hb⟩ := V.covers2 P.pt
  obtain ⟨G, e, hG, hGEstimate2, hGAux⟩ := hEvalEq6 k V D P.pt hP
  obtain ⟨c, hc, hMonoEq⟩ := hGAux b hb
  refine ⟨G, e, hG, hGEstimate2, ?_⟩
  set H := G.map (algebraMap (𝓞 k) k)
  have hH : H.IsHomogeneous e := hG.map _
  have hinj : Function.Injective (algebraMap (V.X.presheaf.stalk P.pt) V.K) :=
    IsFractionRing.injective _ _
  have hv' : ∀ i, V.coord i = algebraMap _ V.K (a i) * w := fun i => by
    simpa [smul_eq_mul] using hWitness i
  have hSumNe : algebraMap _ V.K (a b) ≠ 0 := fun h => V.coordNeZero b (by rw [hv' b, h, zero_mul])
  have hDivBound : ∀ i, V.coord i / V.coord b =
      (algebraMap _ V.K (a b))⁻¹ * algebraMap _ V.K (a i) := fun i => by
    rw [hv', hv', mul_div_mul_right _ _ hw, div_eq_inv_mul]
  have hunit : IsUnit (a b) := by
    obtain ⟨r, hr⟩ := (V.mem_chart_iff2 b P.pt).1 hb i₀
    have : a i₀ = r * a b := hinj (by
      rw [map_mul, hr, hDivBound, mul_right_comm, inv_mul_cancel₀ hSumNe, one_mul])
    exact isUnit_of_mul_isUnit_right (this ▸ hi₀)
  let φ : k →+* V.X.presheaf.stalk P.pt := (V.X.presheaf.germ ⊤ P.pt trivial).hom.comp V.const
  have hPhi2 : (algebraMap _ V.K).comp φ = algebraMap k V.K := by
    ext t
    rw [RingHom.comp_apply, V.algebraMap_eq]
    exact germ_top_algebraMap_eq_generic V P.pt (V.const t)
  have hGProperty : eval₂ φ a H = c * a b ^ e := hinj (by
    rw [eval₂_comp_left, hPhi2, ← aeval_def, map_mul, map_pow, hMonoEq]
    simp_rw [hDivBound]
    rw [aeval_mul_of_homogeneous4 hH, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hSumNe,
      one_pow, one_mul]
    rfl)
  let ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  have hPhiEval5 : ρ.comp φ = algebraMap k F := RingHom.ext fun t => P.constResidue t
  have hyAux12 : aeval y H = ρ (eval₂ φ a H) := by
    rw [eval₂_comp_left, hPhiEval5, aeval_def]
    congr 1
    funext i
    exact hy i
  rw [hyAux12, hGProperty, map_mul, map_pow]
  exact mul_ne_zero (hc.map ρ).ne_zero (pow_ne_zero _ (hunit.map ρ).ne_zero)

end ArithmeticCore.V.SchemeSetting2
