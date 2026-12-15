/- Reading edition
Combines quotient norm divisibility, homogenized Witt vector evaluation, and a Frobenius
power identity to deduce atlas evaluation nonvanishing from nonvanishing at each specified
root.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

namespace ArithmeticCore.AbelianHeights2


section Basics3

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem eval_eq_sum_modByMonic_at_root (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (hDPos13 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
    F.eval ρ = ∑ i : Fin d, (F %ₘ c).coeff i * ρ ^ (i : ℕ) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hlt : (F %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt F hc hc1
  have h1 : F.eval ρ = (F %ₘ c).eval ρ := by
    conv_lhs => rw [← modByMonic_add_div F c]
    simp [hρ]
  rw [h1, eval_eq_sum_range' hlt]
  exact (Fin.sum_univ_eq_sum_range (fun i => (F %ₘ c).coeff i * ρ ^ i) d).symm

open Polynomial in
private theorem eval_at_root_dvd_quotientNorm (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (hDPos13 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ resultantDet c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (quotientMulMatrix c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have hWitness : Matrix.vecMul v M = 0 := by
    funext j
    have hj := eval_eq_sum_modByMonic_at_root c (X ^ (j : ℕ) * h) hc hd hDPos13 ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        quotientMulMatrix, remCoeffs, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have hDetAux4 : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) hWitness
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun hDetAux4 ⟨0, hDPos13⟩
    simpa [v] using this
  have : π (resultantDet c d h) = 0 := by
    rw [resultantDet, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem map_quotientNorm (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (resultantDet c d h) = resultantDet (c.map φ) d (h.map φ) := by
  rw [resultantDet, RingHom.map_det, resultantDet]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, quotientMulMatrix, remCoeffs,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end Basics3

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial AtlasAssembly

section Lemmas7

private theorem aeval_partial_homogenize {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (homogenize14 T n E) = f n ^ (E.support.sup (markedDegree T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (markedDegree T)
  conv_rhs => rw [E.as_sum]
  simp only [homogenize14, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : markedDegree T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have hProdBound : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ markedDegree T m := by
    simp only [Finsupp.prod, markedDegree, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [hProdBound]
  have hD : f n ^ D = f n ^ (D - markedDegree T m) * f n ^ markedDegree T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ markedDegree T m * u ^ markedDegree T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - markedDegree T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem atlas_homogenize_eval_unit_mul (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen)) (E : CoordPoly 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (homogenizeAll E) = U * evalAtPoint3 x E := by
  classical
  unfold homogenizeAll
  rw [aeval_partial_homogenize _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_partial_homogenize _ _ _ (Ring.inverse (x (den false))) (by
    simpa [isCopyCoord, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_partial_homogenize _ _ _ (Ring.inverse (x sharedDen)) (by
    simpa [isCopyCoord, sharedDen] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [isCopyCoord, den]
  have e₂ : ¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true sharedDen := by
    simp [isCopyCoord, sharedDen]
  have e₃ : ¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false sharedDen := by
    simp [isCopyCoord, sharedDen]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [evalAtPoint3, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [dehomogenizedPoint, isCopyCoord, isTransitionCoord, den, sharedDen]

end Lemmas7

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem extMinpoly_monic (c : Bool) : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold extMinpoly
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem eval_map_aeval_at_witt_vector (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (CoordPoly 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (evalAtPoint3 x)).eval ρ = aeval (fun v => ((q v).map (evalAtPoint3 x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem eval_map_chart_substitution (c : Bool) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (coordinatePolynomial2 c) G).map (evalAtPoint3 x)).eval ρ = aeval (copyPointAt c x ρ) G :=
  eval_map_aeval_at_witt_vector x ρ _ G

private theorem atlas_root_eval_of_unit_denominators (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen))
    (ρ : WittVector p S)
    (hMonic51 : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).Monic)
    (hIndexWeightEq : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).natDegree = d')
    (hDPos13 : 0 < d')
    (hρ : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).eval ρ = 0)
    (H : Polynomial (CoordPoly 𝒞 d₀ d'))
    (hN : (aeval x (homogenizeAll (resultantDet (extMinpoly true) d' H))).coeff 0 ≠ 0) :
    ((H.map (evalAtPoint3 x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := atlas_homogenize_eval_unit_mul x h₁ h₂ h₃ (resultantDet (extMinpoly true) d' H)
  rw [hU, map_quotientNorm _ _ _ (extMinpoly_monic true)] at hN
  obtain ⟨k, hk⟩ := eval_at_root_dvd_quotientNorm _ (H.map (evalAtPoint3 x)) hMonic51 hIndexWeightEq hDPos13 ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem atlas_root_norm_of_unit_denominators (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen))
    (ρ : WittVector p S)
    (hMonic51 : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).Monic)
    (hIndexWeightEq : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).natDegree = d')
    (hDPos13 : 0 < d')
    (hρ : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).eval ρ = 0)
    (F : Polynomial (CoordPoly 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (homogenizeAll (reducedCoords2 true F k)) = 0) :
    (F.map (evalAtPoint3 x)).eval ρ = 0 := by
  rw [eval_eq_sum_modByMonic_at_root _ _ hMonic51 hIndexWeightEq hDPos13 ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := atlas_homogenize_eval_unit_mul x h₁ h₂ h₃ (reducedCoords2 true F k)
  rw [hF k] at hE
  have h0 : evalAtPoint3 x ((F %ₘ extMinpoly true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (extMinpoly_monic true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem frobenius_bezout_sum_ne_zero {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (hRatio19 : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), hRatio19 f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem eventual_atlas_eval_ne_zero : normLiftNonvanishing := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ hComponents hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [nondegeneracyPoly, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨hFunction, h_df⟩, hDerivativeAux⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, haAux3⟩, hDeltaAux5⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hFunction
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x sharedDen) := WittVector.isUnit_of_coeff_zero_ne_zero _ hDerivativeAux
  have hRel : ∀ i, aeval x (homogenizeAll (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => hComponents (Sum.inl (true, i))
  obtain ⟨-, -, hEstimate10⟩ := hR
  rw [hEstimate10 (PrimeCoordinates.PrimeFieldClosure p) x ρ hRel (isUnit_iff_ne_zero.mpr hFunction) hsplit]
  have hMonic51 : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hIndexWeightEq : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have hRoot5 : ∀ σ, ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ hFunction) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have hDPos13 : 0 < d' := Fin.pos σ
  have nz := fun H hN => atlas_root_eval_of_unit_denominators x hu₁ hu₂ hu₃ (ρ σ) hMonic51 hIndexWeightEq hDPos13 (hRoot5 σ) H hN
  have formula_eq_zero := fun F hF => atlas_root_norm_of_unit_denominators x hu₁ hu₂ hu₃ (ρ σ) hMonic51 hIndexWeightEq hDPos13 (hRoot5 σ) F hF
  have hAEval := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at hAEval
  have hConstantCoeffNeZero : (copyPointAt true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ haAux3
  have hrel : ∀ G ∈ 𝒞.idealGenerators, aeval (copyPointAt true x (ρ σ)) G = 0 := fun G hG => by
    have := formula_eq_zero _ fun k => hComponents (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [eval_map_chart_substitution] at this
  have hPoint4 : 𝒞.IsPoint2 (copyPointAt true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have hSpan : Ideal.span (𝒞.idealGenerators : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.idealGenerators : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (copyPointAt true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [hSpan]; exact hG))
    · have := nz _ hDeltaAux5
      rwa [eval_map_chart_substitution] at this
  have hbz := formula_eq_zero _ fun k => hComponents (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    eval_map_chart_substitution] at hbz
  have hConstantCoeffEq := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at hConstantCoeffEq
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have hRatio19 := (hP.2 (PrimeCoordinates.PrimeFieldClosure p) (copyPointAt true x (ρ σ)) hPoint4).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hAEval) (pow_ne_zero _ ?_)) (pow_ne_zero _ hConstantCoeffNeZero)
  exact frobenius_bezout_sum_ne_zero p g _
    (fun f => (aeval (copyPointAt true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ hConstantCoeffEq hRatio19 f₀ hf₀

end ArithmeticCore.AbelianHeights2
