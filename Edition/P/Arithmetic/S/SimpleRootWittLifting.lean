/- Reading edition
Lifts a simple root of a reduced bivariate polynomial to length-two Witt vectors over a
Teichmüller coordinate and constructs a corresponding Witt curve model.
-/

module
public import P.Arithmetic.F.FrobeniusDerivationVanishing

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem exists_witt_lift_of_simple_root3 {G : (WittTwo p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (reduceCoeffs2 G) = 0)
    (h1 : aevalAeval x y (derivative (reduceCoeffs2 G)) ≠ 0) :
    ∃ z : WittTwo p K, firstCoeff z = y ∧ (mapWittCoeffs (algebraMap k K) G).evalEval (teichmuller2 x) z = 0 := by
  have hg : aevalAeval x y (derivative (reduceCoeffs2 G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨ofCoeffs y (-aevalAeval x y (secondCoordPolynomial G) / aevalAeval x y (derivative (reduceCoeffs2 G)) ^ p),
    firstCoeff_ofPair _ _, ext_coeffs ?_ ?_⟩
  · rw [first_coord_eval_eval, firstCoeff_teichmuller, firstCoeff_ofPair, h0, map_zero]
  · rw [second_coord_eval_teichmuller_left, firstCoeff_ofPair, secondCoeff_ofPair, secondCoeff_zero, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem exists_witt_curve_model_of_simple_root {G : (WittTwo p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (reduceCoeffs2 G) = 0)
    (h1 : aevalAeval x y (derivative (reduceCoeffs2 G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (WittTwo p k) A) (M : WittCurveModel p k K A) (z : A),
      M.base_proof = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, hZero, hz⟩ := exists_witt_lift_of_simple_root3 h0 h1
  let I : Ideal (WittTwo p k)[X][Y] := Ideal.span {G}
  have hIdealMem : G ∈ I := Ideal.subset_span rfl
  let shiftedElement : (WittTwo p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom firstCoeff))
  have hAevalAeval : ∀ Q, shiftedElement Q = aevalAeval x y (reduceCoeffs2 Q) := fun _ => rfl
  let exists_projection3 : (WittTwo p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I shiftedElement fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hAevalAeval G, h0, mul_zero]
  let J := RingHom.ker exists_projection3
  have : J.IsPrime := RingHom.ker_isPrime exists_projection3
  have hIndexJ : ∀ s : J.primeCompl, exists_projection3 s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := exists_projection3)
    fun s => isUnit_iff_ne_zero.mpr (hIndexJ s)
  have hReductionBound : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (reduceCoeffs2 Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, exists_projection3, Ideal.Quotient.lift_mk, hAevalAeval]
  let f : (WittTwo p k)[X][Y] →ₐ[WittTwo p k] A :=
    (IsScalarTower.toAlgHom (WittTwo p k) ((WittTwo p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have hQAux5 : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (WittTwo p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr hIdealMem, map_zero]
  let evalHom5 : (WittTwo p k)[X][Y] →+* WittTwo p K :=
    (evalEvalRingHom (teichmuller2 x) z).comp (mapRingHom (mapRingHom (mapLattice (algebraMap k K))))
  have hPhiSpec5 : ∀ Q, evalHom5 Q = (mapWittCoeffs (algebraMap k K) Q).evalEval (teichmuller2 x) z := fun _ => rfl
  let genericFiberComparison : (WittTwo p k)[X][Y] ⧸ I →+* WittTwo p K := Ideal.Quotient.lift I evalHom5 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hPhiSpec5 G, hz, mul_zero]
  have hc0 : ∀ a, firstCoeff (genericFiberComparison a) = exists_projection3 a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [genericFiberComparison, exists_projection3, Ideal.Quotient.lift_mk, hPhiSpec5, hAevalAeval, first_coord_eval_eval, firstCoeff_teichmuller, hZero]
  let hom : A →+* WittTwo p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := genericFiberComparison)
    fun s => is_unit_iff_first_coeff_is_unit.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (hIndexJ s))
  have halg : ∀ l : WittTwo p k,
      algebraMap (WittTwo p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (WittTwo p k) ((WittTwo p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      red_algebraMap := fun l => by rw [halg, hReductionBound]; simp [reduceCoeffs2]
      isUnitOfRedNeZero := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (hIndexJ s)
      derivZeroOfCoordZero := fun D hD hCoeff2 => hD.eq_zero_of_separable_relation hCoeff2 hG
        (by rw [hf, hReductionBound, reduce_coeffs_derivative]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨qBase, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (WittTwo p k)[X][Y] ⧸ I)
          refine ⟨qBase, Qs, ?_, ?_⟩
          · rw [hf, hReductionBound, ← hAevalAeval]
            simpa only [← hQs, exists_projection3, Ideal.Quotient.lift_mk] using hIndexJ s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      liftExists3 := ⟨
        { hom := hom
          homRed := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := firstCoeff.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          homAlgebraMap := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, genericFiberComparison, Ideal.Quotient.lift_mk, hPhiSpec5]
            simp [mapWittCoeffs] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [hQAux5, hReductionBound]
    simp [reduceCoeffs2]
  · show red (f X) = y
    rw [hQAux5, hReductionBound]
    simp [reduceCoeffs2]

end ArithmeticCore.FrobeniusProjectiveFiltration
