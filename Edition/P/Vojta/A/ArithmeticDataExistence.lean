/- Reading edition
Proves the generic point lies outside the support of a suitable divisor, that some ideal
generator is nonzero at the theta coordinates, and assembles these into existence of
arithmetic data.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField MvPolynomial SmoothProjModel

private theorem aeval_mul_of_homogeneous5 {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {φ : MvPolynomial (Fin n) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : K)
    (y : Fin n → K) : aeval (fun i => c * y i) φ = c ^ e * aeval y φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

private theorem genericPoint_not_mem_support {k : Type} [Field k] (V : SmoothProjModel k)
    {D : V.X.IdealSheafData} (hD : IsStrictNormalCrossingsDivisor D) : genericPoint V.X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, hIndexJ⟩ := hD (genericPoint V.X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (V.X.presheaf.stalk (genericPoint V.X)) = 0 :=
      ringKrullDim_eq_zero_of_field V.X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at hIndexJ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, hIndexJ]; exact Submodule.mem_top)
    (by rwa [V.X.basicOpen_of_isUnit isUnit_one])

private theorem exists_generator_nonvanishing (hoff : NonvanishingFormOffSupport) (hlift : ThetaFormLift)
    {k : Type} [Field k] [NumberField k] (V : SmoothProjModel k)
    {D : V.X.IdealSheafData} (hD : IsStrictNormalCrossingsDivisor D) {θ : 𝓞 k} (hθ : θ ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) {r : ℕ}
    (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
    (hSpan : ∀ G e, G.IsHomogeneous e → V.VanishesOnSupport θ D G →
      G ∈ Ideal.span (Set.range g)) :
    ∃ j, aeval (V.thetaInterleavedCoords θ) (g j) ≠ 0 := by
  obtain ⟨G, e, hG, hGEstimate2, hunit⟩ := hoff k V D _ (genericPoint_not_mem_support V hD)
  obtain ⟨b, hb⟩ := V.covers2 (genericPoint V.X)
  obtain ⟨c, hc, hMonoEq⟩ := hunit b hb
  obtain ⟨N, L, hN, hL⟩ := hlift k V D θ hθ hgen
  obtain ⟨g', hgPrimeLe, hgPrimeBound3, hg'⟩ := hL G e hG hGEstimate2 b
  have hCoeffBound2 : aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
    rw [← hMonoEq]
    exact (hc.map _).ne_zero
  have hNonneg6 : V.coord b / V.coord 0 ≠ 0 := div_ne_zero (V.coordNeZero b) (V.coordNeZero 0)
  have hScale9 : (fun i => V.coord i / V.coord 0) =
      fun i => V.coord b / V.coord 0 * (V.coord i / V.coord b) := by
    funext i
    field_simp [V.coordNeZero i, V.coordNeZero b, V.coordNeZero 0]
  have hVal2 : aeval (V.thetaInterleavedCoords θ) g' = N * (V.coord b / V.coord 0) ^ L *
      ((V.coord b / V.coord 0) ^ e *
        aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))) := by
    rw [← aeval_mul_of_homogeneous5 (hG.map _), ← hScale9]
    exact hg' V.K _
  have hNonzero : aeval (V.thetaInterleavedCoords θ) g' ≠ 0 := by
    rw [hVal2]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ hNonneg6))
      (mul_ne_zero (pow_ne_zero _ hNonneg6) hCoeffBound2)
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (aeval (R := ℤ) (V.thetaInterleavedCoords θ)) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.2 (h j))
  exact hNonzero (RingHom.mem_ker.1 (hle (hSpan g' (e + L) hgPrimeLe hgPrimeBound3)))

theorem arithmetic_data_exists : ArithmeticDataReduction := by
  intro hprim hIrred12 hrank hDerivative hoff hlift hfin k _ _ V D hD
  obtain ⟨θ, hθ, hgen⟩ := hprim k
  obtain ⟨r, g, deg, hhom, hEvalZero, hSpan⟩ := hfin k V D θ
  exact ⟨⟨θ, hθ, hgen, hIrred12 k V θ hθ hgen,
    Classical.choice (hDerivative k V.K V.dim (hrank k V)), r, g, deg, hhom, hEvalZero, hSpan,
    exists_generator_nonvanishing hoff hlift V hD hθ hgen g hSpan⟩⟩

end ArithmeticCore.V.SchemeSetting2
