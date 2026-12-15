/- Reading edition
Characterizes Galois fixation of geometric points by their coordinates and uses a torsion
basis to construct a finite set of coordinates.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults IntermediateField
open scoped Classical

namespace TorsionCoordinateFieldConstruction

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def pointCoordinates2 : ArithmeticResults.GeometricPoints W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem galois_fixed_iff_coordinates_fixed (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : ArithmeticResults.GeometricPoints W) : galoisAction W σ T = T ↔ ∀ a ∈ pointCoordinates2 W T, σ a = a := by
  cases T with
  | zero => simp [pointCoordinates2]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [pointCoordinates2, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem map_mem_coordinates_galois_action (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : ArithmeticResults.GeometricPoints W) (a : AlgebraicClosure F) (ha : a ∈ pointCoordinates2 W T) :
    σ a ∈ pointCoordinates2 W (galoisAction W σ T) := by
  cases T with
  | zero => simp [pointCoordinates2] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [pointCoordinates2, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end TorsionCoordinateFieldConstruction

open TorsionCoordinateFieldConstruction in
theorem torsion_coordinates_of_basis : TorsionCoordinateFieldConstruction := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => pointCoordinates2 W (e v)) with hS4
  have hS : ∀ a, a ∈ S ↔ ∃ T : ArithmeticResults.GeometricPoints W, p • T = 0 ∧ a ∈ pointCoordinates2 W T := by
    intro a
    simp only [hS4, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hWitness⟩
      refine ⟨e v, ?_, hWitness⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, haSpec⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨galoisAction W σ T, ?_, map_mem_coordinates_galois_action W σ T a haSpec⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [galois_fixed_iff_coordinates_fixed]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (galois_fixed_iff_coordinates_fixed W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end ArithmeticCore.ExtendedVars.RationalPlaces
