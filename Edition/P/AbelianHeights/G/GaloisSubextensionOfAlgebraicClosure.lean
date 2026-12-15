/- Reading edition
Proves that for nested number fields K ≤ L inside the algebraic closure of ℚ satisfying a
given condition, L is Galois over K, by transporting normality through the
scalar-extension identification.
-/

module
public import P.AbelianHeights.T.ThetaModelHeightAndDiscriminant

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private theorem normal_extendScalars_of_cond {K L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h : K ≤ L) (hs : IsStableUnderBaseAutomorphisms K L) : Normal K (IntermediateField.extendScalars h) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact hs (σ.restrictScalars ℚ) (fun k ↦ σ.commutes k) y hy

private def extendScalarsAlgEquiv {K L : IntermediateField ℚ (AlgebraicClosure ℚ)} (h : K ≤ L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IntermediateField.extendScalars h ≃ₐ[K] L :=
  letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

public theorem isGalois_of_le_of_cond : isGalois_of_stable := by
  intro K L _ h hs
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := normal_extendScalars_of_cond h hs
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.mk
  exact IsGalois.of_algEquiv (extendScalarsAlgEquiv h)

end ArithmeticCore.AbelianHeights2
