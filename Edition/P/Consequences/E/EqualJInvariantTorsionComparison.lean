/- Reading edition
For curves with equal nonexceptional j over a finite extension, constructs torsion bases
giving Galois representations equal up to sign and bounds the restricted image index.
-/

module
public import P.Consequences.M.ModPGaloisRepresentationOfTorsion
public import P.Consequences.P.PointAndHomomorphismSignRigidity
public import P.Consequences.W.WeierstrassChangeParameterUniqueness
public import P.Consequences.A.AbsoluteGaloisComparisonForExtensions

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem point_map_scalar_tower {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem point_map_eq_self_of_forall_eq {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem exists_point_equiv_of_variable_change (hCoverSupport : VariableChangePointEquivalence) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact hCoverSupport L A C

private theorem j_inv_eq_elliptic_j {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    jInv2 E = E.j := by
  rw [WeierstrassCurve.j_eq, jInv2, div_eq_inv_mul]

private theorem j_inv_map {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    jInv2 (E.map f) = f (jInv2 E) := by
  simp only [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem exists_signed_torsion_comparison (hCoverSupport : VariableChangePointEquivalence) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv2 V) = jInv2 W) (hjZero : jInv2 W ≠ 0) (hj₁ : jInv2 W ≠ 1728)
    {hEq9 : (Fin 2 → ZMod p) →+ GeometricPoints V} (hCombMem : IsTorsionBasis V p hEq9) :
    ∃ (hWEq4 : (Fin 2 → ZMod p) →+ GeometricPoints W) (heAux5 : IsTorsionBasis W p hWEq4)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((galoisRepresentation hCombMem).comp ρ).range.relIndex (galoisRepresentation hCombMem).range ≤ finrank K F ∧
        ∀ σ, galoisRepresentation hCombMem (ρ σ) = galoisRepresentation heAux5 σ ∨ galoisRepresentation hCombMem (ρ σ) =
            -galoisRepresentation heAux5 σ := by
  obtain ⟨ι, ρ, hMapRhoNe, hBoundAux, hρ⟩ := exists_galois_map_index_le_finrank K F
  have hDeltaV : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have hDeltaW2 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have hJEq7 : jInv2 (V.baseChange (AlgebraicClosure F)) = jInv2 (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, j_inv_map, j_inv_map, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hDeltaV⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hDeltaW2⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← j_inv_eq_elliptic_j, ← j_inv_eq_elliptic_j, hJEq7])
  obtain ⟨ψ, hψ⟩ := exists_point_equiv_of_variable_change hCoverSupport hC
  let pointMap3 : GeometricPoints V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have hPointInj : Function.Injective pointMap3 := WeierstrassCurve.Affine.Point.map_injective _
  have hPointSurj : Function.Surjective pointMap3 := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [pointMap3]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact point_map_eq_self_of_forall_eq _ (fun x ↦ by simp) Q⟩
  let hWEq4 : (Fin 2 → ZMod p) →+ GeometricPoints W := ψ.symm.toAddMonoidHom.comp (pointMap3.comp hEq9)
  have heAux5 : IsTorsionBasis W p hWEq4 := by
    refine ⟨ψ.symm.injective.comp (hPointInj.comp hCombMem.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := hPointSurj (ψ T)
    have hQp : p • Q = 0 := hPointInj (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := hCombMem.2 Q hQp
    exact ⟨v, by simp [hWEq4, hQ]⟩
  refine ⟨hWEq4, heAux5, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (galoisRepresentation hCombMem).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hBoundAux) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hJInv : jInv2 (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (jInv2 W) :=
    j_inv_map W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ hjZero <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← hJInv, ← hJEq7, jInv2, h, map_zero]; simp
  have hC6 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← hJInv, ← hJEq7, jInv2, map_ofNat, div_eq_iff hDeltaV]
      linear_combination -hrel
  have hConstantMap : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have hSigmaImage : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have hWStable : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← hSigmaImage, WeierstrassCurve.map_variableChange, hC, hWStable]
    exact variable_change_sq_u_and_r_eq hc₄ hC6 hC hC'
  let restrictHom2 : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, pointMap3 (galoisAction V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (restrictHom2 σ) (pointMap3 Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (restrictHom2 σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (hMapRhoNe σ)
    simp only [pointMap3, galoisAction, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, galoisAction W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (restrictHom2 σ) R) ∨
      galoisAction W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (restrictHom2 σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := hConstantMap σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (restrictHom2 σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have hFix : galoisAction W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine eq_or_neg_of_x_rep_eq2 hFix hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, point_map_scalar_tower] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have hAux4 : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [point_map_scalar_tower]
    refine mul_left_cancel₀ hAux4 ?_
    simp only [restrictHom2, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, galoisAction W σ (hWEq4 v) = hWEq4 ((galoisRepresentation hCombMem (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      galoisAction W σ (hWEq4 v) = -hWEq4 ((galoisRepresentation hCombMem (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : hWEq4 ((galoisRepresentation hCombMem (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (restrictHom2 σ) (pointMap3 (hEq9 v))) := by
      simp only [hWEq4, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← galoisAction_eq_rep_mulVec, hA]
    rw [h]
    exact hB σ (pointMap3 (hEq9 v))
  rcases eq_or_neg_of_pointwise_eq_or_neg ((galoisAction W σ).comp hWEq4)
      (hWEq4.comp (Matrix.mulVecLin (galoisRepresentation hCombMem (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (galoisRepresentation_eq_of_action heAux5 fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [galoisRepresentation_eq_of_action heAux5 (g := -galoisRepresentation hCombMem (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end ArithmeticResults.DegreeTheory
