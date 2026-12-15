/- Reading edition
Adjoins roots of irreducible factors of a specialized polynomial and constructs finitely
many generic Witt families covering compatible evaluations through the prescribed
truncation.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.M.MonicFactorsAndResidueLifts

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
  ProjectiveEstimates.OrderedLevels.ResidueLifting
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section ResidueLifting
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p)) (n : ℕ) (hn : 0 < n)

private theorem lifted_factor_irreducible (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜
    c)).length) :
    Fact (Irreducible (ResidueLifting.liftedFactor (PrimeFieldClosure p) s n (ResidueLifting.specializedEquation 𝓜 c) hn i)) :=
  ⟨ResidueLifting.liftedFactor_irreducible (PrimeFieldClosure p) s n (ResidueLifting.specializedEquation_monic 𝓜 c) hn i⟩

private abbrev FactorRootField (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜
    c)).length) : Type :=
  AdjoinRoot (ResidueLifting.liftedFactor (PrimeFieldClosure p) s n (ResidueLifting.specializedEquation 𝓜 c) hn i)

private def coordinateToRootField (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜 c)).length) :
    ResidueLifting.LevelRing (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] FactorRootField 𝓜 c n hn i :=
  ((Algebra.ofId (ResidueLifting.LevelField (PrimeFieldClosure p) s n) (FactorRootField 𝓜 c n hn i)).restrictScalars (PrimeFieldClosure
      p)).comp
    (IsScalarTower.toAlgHom (PrimeFieldClosure p) (ResidueLifting.LevelRing (PrimeFieldClosure p) s n)
        (ResidueLifting.LevelField (PrimeFieldClosure p) s
        n))

private def genericRootWittFamily (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜 c)).length)
    :
    CoordinateFamily p (Fin s) (FactorRootField 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then coordinateToRootField 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem ev_generic_root_witt_family (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜
    c)).length) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) (genericRootWittFamily 𝓜 c n hn i) = coordinateToRootField 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, genericRootWittFamily, w.2]
    rfl

private theorem coordinate_to_root_field_injective (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜
    c)).length) :
    Function.Injective (coordinateToRootField 𝓜 c n hn i) := by
  have := lifted_factor_irreducible 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (ResidueLifting.LevelRing (PrimeFieldClosure p) s n) (ResidueLifting.LevelField (PrimeFieldClosure p) s
      n)
  exact (algebraMap (ResidueLifting.LevelField (PrimeFieldClosure p) s n) (FactorRootField 𝓜 c n hn i)).injective h

private theorem constant_eval_generic_root_family (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜
    c)).length) :
    ResidueLifting.residueEval (genericRootWittFamily 𝓜 c n hn i) = (coordinateToRootField 𝓜 c n hn i).comp
        (ResidueLifting.renameZeroCoords (PrimeFieldClosure p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [ResidueLifting.residueEval, genericRootWittFamily, hn, ResidueLifting.renameZeroCoords,
        ResidueLifting.baseCoordinate]

private theorem mapped_factor_eval_root_eq_zero (i : Fin (ResidueLifting.factorList (ResidueLifting.specializedEquation 𝓜
    c)).length) :
    ((ResidueLifting.normalizedFactor (ResidueLifting.specializedEquation 𝓜 c) i).map
      (ResidueLifting.residueEval (genericRootWittFamily 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorRootField 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (ResidueLifting.residueEval (genericRootWittFamily 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorRootField 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (ResidueLifting.toLevelField2 (PrimeFieldClosure p) s n hn) := by
    rw [constant_eval_generic_root_family]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end ResidueLifting

theorem exists_finite_generic_witt_cover : finiteGenericRealizations := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : ResidueLifting.specializedDenominator2 𝓜 c = 0
  · refine ⟨0, fun _ => PrimeFieldClosure p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' theta3 v' h _ => ?_⟩
    exfalso
    have h0 : (evalParamsAndVars (ResidueLifting.liftedConstants c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [ResidueLifting.constantCoeff_eval_specialization]
      change ResidueLifting.residueEval T' (ResidueLifting.specializedDenominator2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := ResidueLifting.specializedEquation 𝓜 c with hqDef
  have hq : q.Monic := ResidueLifting.specializedEquation_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (ResidueLifting.liftedFactor (PrimeFieldClosure p) s n q hn i)) :=
      lifted_factor_irreducible 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (FactorRootField 𝓜 c n hn i))
      (v : CoordinateFamily p Φ (FactorRootField 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        isWittFrameRealization 𝓜 p c (genericRootWittFamily 𝓜 c n hn i) Θ v := fun i =>
    ResidueLifting.exists_lift_of_residue_root 𝓜 hM hc _ _
      (by
        rw [constant_eval_generic_root_family, AlgHom.comp_apply]
        intro h0
        have h1 : ResidueLifting.renameZeroCoords (PrimeFieldClosure p) s n hn (ResidueLifting.specializedDenominator2 𝓜 c) = 0 :=
          coordinate_to_root_field_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (ResidueLifting.levelEmbedding_injective (PrimeFieldClosure p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (ResidueLifting.specializedEquation 𝓜 c).map (ResidueLifting.residueEval (genericRootWittFamily 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorRootField 𝓜 c n hn i) =
              (ResidueLifting.normalizedFactor q i * ResidueLifting.productExceptFactor q i).map (ResidueLifting.residueEval
                  (genericRootWittFamily 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorRootField 𝓜 c n hn i)
                    by rw [ResidueLifting.normalizedFactor_mul_cofactor hq i],
          Polynomial.map_mul, Polynomial.eval_mul, mapped_factor_eval_root_eq_zero, zero_mul])
  choose Θ v hConstructionSpec2 hParamsAt using hex
  let G : Option (Fin s) → MvPolynomial Φ (PrimeFieldClosure p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hMemI : ∀ i, vanishesOnIdeal I (ResidueLifting.liftedConstants c (FactorRootField 𝓜 c n hn i)) :=
      fun i =>
    ResidueLifting.ideal_vanishing_map (WittVector.map (algebraMap (PrimeFieldClosure p) (FactorRootField 𝓜 c n hn i))) hc
  have hAevalEq : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (ResidueLifting.productExceptFactor q i))) =
        ((ResidueLifting.productExceptFactor q i).map (ResidueLifting.residueEval (genericRootWittFamily 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PrimeFieldClosure p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hMemI j) (hParamsAt j).1 (hParamsAt j).2.1 (hParamsAt j).2.2
    have hCeFirst := (hCe _ _ _ _ _ (hMemI j) (hParamsAt j).1 (hParamsAt j).2.1 (hParamsAt j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (genericRootWittFamily 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff hCeFirst
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, ResidueLifting.aeval_optionEquivLeft_symm]
    rfl
  refine ⟨(ResidueLifting.factorList q).length, FactorRootField 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, genericRootWittFamily 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (ResidueLifting.productExceptFactor q i)),
    fun i => ⟨hParamsAt i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [ev_generic_root_witt_family]; exact coordinate_to_root_field_injective 𝓜 c n hn i
  · refine (ResidueLifting.total_degree_aeval_le_of_degree_le_one2 G hG _).trans ?_
    have hsym := ResidueLifting.totalDegree_optionEquiv_le q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [hqDef, ResidueLifting.specializedEquation, Polynomial.coeff_map]
        exact (ResidueLifting.totalDegree_constant_eval_le _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (ResidueLifting.normalizedFactor q i) ≠ 0 := fun h =>
      (ResidueLifting.normalizedFactor_monic hq i).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (ResidueLifting.productExceptFactor q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => ResidueLifting.normalizedFactor_monic hq k).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← ResidueLifting.normalizedFactor_mul_cofactor hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hAevalEq]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hMemI i) (hParamsAt i).1 (hParamsAt i).2.1 (hParamsAt i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, ResidueLifting.constantCoeff_evalAtRoot, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← ResidueLifting.normalizedFactor_mul_cofactor hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hConstructionSpec2 i, mapped_factor_eval_root_eq_zero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [ResidueLifting.productExceptFactor, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hConstructionSpec2 j]
      exact mapped_factor_eval_root_eq_zero 𝓜 c n hn j
  · intro Ω' _ _ T' theta3 v' h hinj
    have hMemOmega : vanishesOnIdeal I (ResidueLifting.liftedConstants c Ω') :=
      ResidueLifting.ideal_vanishing_map (WittVector.map (algebraMap (PrimeFieldClosure p) Ω')) hc
    obtain ⟨thetaTwist, v'', h'', hTwistProp, hv''⟩ := ResidueLifting.exists_glb_finite_approx 𝓜 hM hc hn h
    let μ : ResidueLifting.LevelField (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (ResidueLifting.LevelRing (PrimeFieldClosure p) s n) (ResidueLifting.LevelField (PrimeFieldClosure p) s
        n) x) =
        ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PrimeFieldClosure p)
        (fun _ : Fin s => n) T').comp (ResidueLifting.renameZeroCoords (PrimeFieldClosure p) s n hn) =
            ResidueLifting.residueEval T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, ResidueLifting.renameZeroCoords, rename_X, ResidueLifting.residueEval, aeval_X, ev]
        exact aeval_X _ _
    have hEvalMap : (q.map (ResidueLifting.residueEval T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω')).eval
        (theta3.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (ResidueLifting.constantCoeff_evalAtRoot c T' theta3 𝓜.W).symm
    rw [← ResidueLifting.prod_normalizedFactor hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hEvalMap
    obtain ⟨i, -, hi⟩ := hEvalMap
    have hcomp : (μ : ResidueLifting.LevelField (PrimeFieldClosure p) s n →+* Ω').comp (ResidueLifting.toLevelField2 (PrimeFieldClosure p)
        s n hn) =
        (ResidueLifting.residueEval T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have hEvalTwo : Polynomial.eval₂ (μ : ResidueLifting.LevelField (PrimeFieldClosure p) s n →+* Ω') (theta3.coeff 0)
        (ResidueLifting.liftedFactor (PrimeFieldClosure p) s n q hn i) = 0 := by
      rw [ResidueLifting.liftedFactor, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (ResidueLifting.liftedFactor (PrimeFieldClosure p) s n q hn i) μ (theta3.coeff 0) hEvalTwo
    have hChiEv : ∀ x, χ (coordinateToRootField 𝓜 c n hn i x) = ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of hEvalTwo
    have hChiRoot : χ (AdjoinRoot.root _) = theta3.coeff 0 := AdjoinRoot.lift_root hEvalTwo
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : FactorRootField 𝓜 c n hn i →+* Ω') ∘
        ResidueLifting.liftedConstants c (FactorRootField 𝓜 c n hn i) = ResidueLifting.liftedConstants c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : FactorRootField 𝓜 c n hn i →+* Ω') ∘ genericRootWittFamily 𝓜 c n hn i =
        ResidueLifting.truncateCoords n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, genericRootWittFamily, ResidueLifting.truncateCoords]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hChiEv, ev]
        exact aeval_X _ _
      · simp [hk]
    have hMapW := ResidueLifting.map_point2 𝓜 (WittVector.map (χ : FactorRootField 𝓜 c n hn i →+* Ω'))
        (hParamsAt i)
    rw [hP, hT] at hMapW
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) Ω').injective p
    have hMapTheta : WittVector.map (χ : FactorRootField 𝓜 c n hn i →+* Ω') (Θ i) = thetaTwist := by
      refine ResidueLifting.eq_of_simple_root_of_coeff_zero_eq (𝓜.W.map (evalParamsAndVars (ResidueLifting.liftedConstants c Ω')
          (ResidueLifting.truncateCoords n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hMapW.2.1
      · rw [WittVector.map_coeff, hConstructionSpec2 i, hTwistProp]
        exact hChiRoot.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hMemOmega h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hMapV : WittVector.map (χ : FactorRootField 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hMapTheta]
      exact hMapW.2.2 f
    rw [← hv'' f j hj, ← hMapV, WittVector.map_coeff]
    rfl

end ArithBounds.ProjectiveEstimates.OrderedLevels
