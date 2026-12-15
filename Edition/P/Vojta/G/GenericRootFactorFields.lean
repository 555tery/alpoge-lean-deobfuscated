/- Reading edition
Constructs, for each irreducible factor of a specialized equation, its root field and a
generic Witt family there, showing injectivity of the coordinate map and vanishing of the
factor at the root.
-/

module
public import P.Vojta.L.LaurentFrameFrobeniusDecompositions
public import P.Vojta.R.ResidueFactorizationAndWittLifting

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.WittConstruction ArithmeticCore.V.FourPointHypotheses.WittLifting
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section WittLifting
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p)) (n : ℕ) (hn : 0 < n)

private theorem irreducible_liftedFactor (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    Fact (Irreducible (mappedMonicFactor (PrimeFieldClosure p) s n (residuePolynomial2 𝓜 c) hn i)) :=
  ⟨mappedMonicFactor_irreducible (PrimeFieldClosure p) s n (residuePolynomial_monic 𝓜 c) hn i⟩

private abbrev FactorField (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) : Type :=
  AdjoinRoot (mappedMonicFactor (PrimeFieldClosure p) s n (residuePolynomial2 𝓜 c) hn i)

private def factorAlgHom (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] FactorField 𝓜 c n hn i :=
  ((Algebra.ofId (LevelFractionField (PrimeFieldClosure p) s n) (FactorField 𝓜 c n hn i)).restrictScalars (PrimeFieldClosure p)).comp
    (IsScalarTower.toAlgHom (PrimeFieldClosure p) (TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n) (LevelFractionField (PrimeFieldClosure p) s n))

private def factorWittPoint (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    CoordinateFamily p (Fin s) (FactorField 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then factorAlgHom 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem ev_factorWittPoint (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) (factorWittPoint 𝓜 c n hn i) = factorAlgHom 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, factorWittPoint, w.2]
    rfl

private theorem factorAlgHom_injective (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    Function.Injective (factorAlgHom 𝓜 c n hn i) := by
  have := irreducible_liftedFactor 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n) (LevelFractionField (PrimeFieldClosure p) s n)
  exact (algebraMap (LevelFractionField (PrimeFieldClosure p) s n) (FactorField 𝓜 c n hn i)).injective h

private theorem residueEval_factorWittPoint (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    evalResidueVars (factorWittPoint 𝓜 c n hn i) = (factorAlgHom 𝓜 c n hn i).comp (renameToZeroCoord (PrimeFieldClosure p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [evalResidueVars, factorWittPoint, hn, renameToZeroCoord, zeroCoordIdx6]

private theorem normalizedFactor_eval_root (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    ((monicFactor (residuePolynomial2 𝓜 c) i).map
      (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (levelFractionHom (PrimeFieldClosure p) s n hn) := by
    rw [residueEval_factorWittPoint]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end WittLifting

theorem finite_generic_realizations : FiniteGenericWittComponents := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : residueDenominator2 𝓜 c = 0
  · refine ⟨0, fun _ => PrimeFieldClosure p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' thetaBase2 v' h _ => ?_⟩
    exfalso
    have h0 : (evaluationHom2 (baseChangeParams c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [coeff_zero_eval_params_vars]
      change evalResidueVars T' (residueDenominator2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := residuePolynomial2 𝓜 c with hqDef
  have hq : q.Monic := residuePolynomial_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (mappedMonicFactor (PrimeFieldClosure p) s n q hn i)) := irreducible_liftedFactor 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (FactorField 𝓜 c n hn i))
      (v : CoordinateFamily p Φ (FactorField 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsWittPoint 𝓜 p c (factorWittPoint 𝓜 c n hn i) Θ v := fun i =>
    exists_wittFrameRealization_of_residue_root 𝓜 hM hc _ _
      (by
        rw [residueEval_factorWittPoint, AlgHom.comp_apply]
        intro h0
        have h1 : renameToZeroCoord (PrimeFieldClosure p) s n hn (residueDenominator2 𝓜 c) = 0 :=
          factorAlgHom_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (levelInclusion_injective (PrimeFieldClosure p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (residuePolynomial2 𝓜 c).map (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i) =
              (monicFactor q i * cofactor2 q i).map (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i) by rw [monicFactor_mul_cofactor hq i],
          Polynomial.map_mul, Polynomial.eval_mul, normalizedFactor_eval_root, zero_mul])
  choose Θ v hThetaPos hCoeffBound15 using hex
  let G : Option (Fin s) → MvPolynomial Φ (PrimeFieldClosure p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hCompat : ∀ i, VanishesOnIdeal I (baseChangeParams c (FactorField 𝓜 c n hn i)) := fun i =>
    vanishesOnIdeal_comp2 (WittVector.map (algebraMap (PrimeFieldClosure p) (FactorField 𝓜 c n hn i))) hc
  have hAevalEq : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (cofactor2 q i))) =
        ((cofactor2 q i).map (evalResidueVars (factorWittPoint 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PrimeFieldClosure p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hCompat j) (hCoeffBound15 j).1 (hCoeffBound15 j).2.1 (hCoeffBound15 j).2.2
    have hCeFirst := (hCe _ _ _ _ _ (hCompat j) (hCoeffBound15 j).1 (hCoeffBound15 j).2.1 (hCoeffBound15 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (factorWittPoint 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff hCeFirst
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aeval_optionEquivLeft_symm]
    rfl
  refine ⟨(factorList q).length, FactorField 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, factorWittPoint 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (cofactor2 q i)),
    fun i => ⟨hCoeffBound15 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [ev_factorWittPoint]; exact factorAlgHom_injective 𝓜 c n hn i
  · refine (totalDegree_aeval_le_of_degree_le_one G hG _).trans ?_
    have hsym := totalDegree_optionEquivLeft_symm_le q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [hqDef, residuePolynomial2, Polynomial.coeff_map]
        exact (totalDegree_evalParamsVars_le _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (monicFactor q i) ≠ 0 := fun h =>
      (monicFactor_monic hq i).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (cofactor2 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicFactor_monic hq k).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← monicFactor_mul_cofactor hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hAevalEq]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hCompat i) (hCoeffBound15 i).1 (hCoeffBound15 i).2.1 (hCoeffBound15 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, coeff_zero_evalCoeffPoly, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← monicFactor_mul_cofactor hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hThetaPos i, normalizedFactor_eval_root] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [cofactor2, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hThetaPos j]
      exact normalizedFactor_eval_root 𝓜 c n hn j
  · intro Ω' _ _ T' thetaBase2 v' h hinj
    have hOmegaCompat : VanishesOnIdeal I (baseChangeParams c Ω') :=
      vanishesOnIdeal_comp2 (WittVector.map (algebraMap (PrimeFieldClosure p) Ω')) hc
    obtain ⟨hBase, v'', h'', hVProp, hv''⟩ := exists_glb_finite_approx 𝓜 hM hc hn h
    let μ : LevelFractionField (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n) (LevelFractionField (PrimeFieldClosure p) s n) x) =
        ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T').comp (renameToZeroCoord (PrimeFieldClosure p) s n hn) = evalResidueVars T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, renameToZeroCoord, rename_X, evalResidueVars, aeval_X, ev]
        exact aeval_X _ _
    have hEvalMap : (q.map (evalResidueVars T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω')).eval (thetaBase2.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (coeff_zero_evalCoeffPoly c T' thetaBase2 𝓜.W).symm
    rw [← prod_monicFactor_eq hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hEvalMap
    obtain ⟨i, -, hi⟩ := hEvalMap
    have hcomp : (μ : LevelFractionField (PrimeFieldClosure p) s n →+* Ω').comp (levelFractionHom (PrimeFieldClosure p) s n hn) =
        (evalResidueVars T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have hEvalTwo : Polynomial.eval₂ (μ : LevelFractionField (PrimeFieldClosure p) s n →+* Ω') (thetaBase2.coeff 0)
        (mappedMonicFactor (PrimeFieldClosure p) s n q hn i) = 0 := by
      rw [mappedMonicFactor, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (mappedMonicFactor (PrimeFieldClosure p) s n q hn i) μ (thetaBase2.coeff 0) hEvalTwo
    have hChiEv : ∀ x, χ (factorAlgHom 𝓜 c n hn i x) = ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of hEvalTwo
    have hChiRoot : χ (AdjoinRoot.root _) = thetaBase2.coeff 0 := AdjoinRoot.lift_root hEvalTwo
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') ∘
        baseChangeParams c (FactorField 𝓜 c n hn i) = baseChangeParams c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') ∘ factorWittPoint 𝓜 c n hn i =
        truncateFamily n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, factorWittPoint, truncateFamily]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hChiEv, ev]
        exact aeval_X _ _
      · simp [hk]
    have hWittMap := isPoint_map2 𝓜 (WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω')) (hCoeffBound15 i)
    rw [hP, hT] at hWittMap
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) Ω').injective p
    have hMapTheta : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') (Θ i) = hBase := by
      refine witt_root_unique_of_isUnit_derivative (𝓜.W.map (evaluationHom2 (baseChangeParams c Ω') (truncateFamily n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hWittMap.2.1
      · rw [WittVector.map_coeff, hThetaPos i, hVProp]
        exact hChiRoot.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hOmegaCompat h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hMapV : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hMapTheta]
      exact hWittMap.2.2 f
    rw [← hv'' f j hj, ← hMapV, WittVector.map_coeff]
    rfl

end ArithmeticCore.V.FourPointHypotheses
