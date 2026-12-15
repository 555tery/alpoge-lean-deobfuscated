/- Reading edition
Shows that normalized coordinates of a multiple belong to the specialisation algebra and
specialize to coordinates of the corresponding multiple under unit and inverse hypotheses.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction

theorem specialise_normalized_nsmul_coords (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {basePoint29 : S.G.RationalPoint2 Ω} {ξ : Fin (S.r + 1) → Ω} (hXiMem : ∀ l, ξ l ∈ A) (hHas7 : basePoint29.Has2 ξ) {P : S.G.RationalPoint2 S.E}
    (hP : P.Has2 fun l => φ ⟨ξ l, hXiMem l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {compositeMap : Fin (S.r + 1) → Ω}
    (hXiNonzero : (R • basePoint29).Has2 compositeMap) (ho' : compositeMap o' = 1)
    (hUnitImage : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * compositeMap l = 1 → φ a ≠ 0) :
    ∃ hCombinedMem : ∀ l, compositeMap l ∈ A, (R • P).Has2 fun l => φ ⟨compositeMap l, hCombinedMem l⟩ := by
  classical
  obtain ⟨J, hIndexJ, -⟩ := S.exists_coupling A.val Subtype.val_injective φ
  have hmem : (basePoint29, P) ∈ J := (hIndexJ basePoint29 P).2 ⟨fun l => ⟨ξ l, hXiMem l⟩, hHas7, hP⟩
  have hMemR2 : (R • basePoint29, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, hzMem3, hEvalAux⟩ := (hIndexJ _ _).1 hMemR2
  obtain ⟨u, -, hu⟩ := hzMem3.exists_finite_approx_smul hXiNonzero
  have hSpecialization2 : ∀ l, compositeMap l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨hRegular, toHeightOne⟩ : ∃ hRegular, φ (z hRegular) ≠ 0 := by
    by_contra h
    push Not at h
    exact hEvalAux.ne_zero_of_ne_zero (funext h)
  obtain ⟨v, hWitness⟩ := hunit _ toHeightOne
  have hzEq : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * compositeMap hRegular = 1 := by
      have hVEq : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [hSpecialization2, Subalgebra.coe_mul, ← hWitness]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [hVEq, mul_one, ← hSpecialization2, ho']
    have h2 := hUnitImage _ hRegular h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ hzEq
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← hSpecialization2, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have hZero : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ hZero (h2.trans h1.symm)
  have hMemAlgebra : ∀ l, compositeMap l ∈ A := fun l => by
    rw [hSpecialization2, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨hMemAlgebra, ?_⟩
  have hFun : (fun l => φ ⟨compositeMap l, hMemAlgebra l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨compositeMap l, hMemAlgebra l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [hSpecialization2, hwu])
    simp [this, map_mul]
  rw [hFun]
  refine hEvalAux.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
