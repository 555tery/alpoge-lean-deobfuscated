/- Reading edition
Constructs derivations from the Jacobian adjugate that preserve the equation ideal and
uses a minimal prime to lift a regular point to a generic solution.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.D.DerivationsOnFractionFields
public import P.Vojta.H.HypersurfaceNonDensityViaLogForms

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial Matrix ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def rationalEquation (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def equationIdeal : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => rationalEquation ρ i.1)

private def jacobianMatrix4 : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (rationalEquation ρ i)

private def dependentCorrection (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((jacobianMatrix4 T ρ).adjugate *ᵥ fun i => pderiv t (rationalEquation ρ i.1))

private def correctedDerivation (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (jacobianMatrix4 T ρ).det • pderiv t + ∑ j, dependentCorrection T ρ t j • pderiv j.1

private theorem infinitesimal_derivation_apply (t : ι) (r : MvPolynomial ι ℚ) :
    correctedDerivation T ρ t r = (jacobianMatrix4 T ρ).det * pderiv t r +
      ∑ j, dependentCorrection T ρ t j * pderiv j.1 r := by
  rw [correctedDerivation, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem infinitesimal_deriv_equation_eq_zero (t : ι) (i : {i // i ∉ T}) :
    correctedDerivation T ρ t (rationalEquation ρ i.1) = 0 := by
  set J := jacobianMatrix4 T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (rationalEquation ρ i.1)
  have hAdjMul : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, dependentCorrection T ρ t j * pderiv j.1 (rationalEquation ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [dependentCorrection, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [infinitesimal_derivation_apply, hsum, hAdjMul]
  ring

private theorem infinitesimal_deriv_free_variable (t : ι) {s : ι} (hs : s ∈ T) :
    correctedDerivation T ρ t (X s) = if s = t then (jacobianMatrix4 T ρ).det else 0 := by
  rw [infinitesimal_derivation_apply]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem infinitesimal_deriv_mem_equation_ideal (t : ι) :
    ∀ a ∈ equationIdeal T ρ, correctedDerivation T ρ t a ∈ equationIdeal T ρ := by
  intro a ha
  rw [equationIdeal] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [infinitesimal_deriv_equation_eq_zero]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem aeval_jacobianDet_ne_zero {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : IsRegularSystemAt T ρ x) :
    aeval x (jacobianMatrix4 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, hVNeZero, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun hMulVecZero ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, jacobianMatrix4, of_apply,
      rationalEquation, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact hVNeZero (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem generic_solution_of_minimal_prime {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : IsRegularSystemAt T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (equationIdeal T ρ).minimalPrimes)
    (hLeKer : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (hKerIff6 : ∀ r, f r = 0 ↔ r ∈ q) (hFraction2 : IsFractionPresented f) :
    gen (fun l => f (X l)) = ⊤ ∧ Specialises2 (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (ring_hom_eq_aeval_images f r).symm
  have hAevalEq : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have hDetNe : f (jacobianMatrix4 T ρ).det ≠ 0 := fun h =>
    aeval_jacobianDet_ne_zero T ρ hx (RingHom.mem_ker.1 (hLeKer ((hKerIff6 _).1 h)))
  have hPreserveZero : ∀ t r, f r = 0 → f (correctedDerivation T ρ t r) = 0 := fun t r hr =>
    (hKerIff6 _).2 (deriv_mem_minimal_prime _ (infinitesimal_deriv_mem_equation_ideal T ρ t) hq
      ((hKerIff6 r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (jacobianMatrix4 T ρ).det)⁻¹ • extendDerivation (correctedDerivation T ρ t) hFraction2 (hPreserveZero t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, extend_derivation_apply_image, infinitesimal_deriv_free_variable T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ hDetNe
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := hFraction2 y
    exact div_mem (hmem a) (hmem b)
  · rw [hAevalEq, hKerIff6] at hg
    have := RingHom.mem_ker.1 (hLeKer hg)
    rwa [aeval_map_algebraMap] at this
  · rw [hAevalEq]
    exact (hKerIff6 _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := ArithmeticCore.V.importedCharts.algebraicIndependent_of_dual_derivs (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem regular_system_generic_lift : charZeroPolynomialStatement := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : equationIdeal T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (rationalEquation ρ i.1) = 0
    rw [rationalEquation, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, hLeKer⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have hKerIff6 : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hFraction2 : IsFractionPresented f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, generic_solution_of_minimal_prime T ρ hx hq hLeKer f hKerIff6 hFraction2⟩

end ArithmeticCore.V.Vojta.Field
