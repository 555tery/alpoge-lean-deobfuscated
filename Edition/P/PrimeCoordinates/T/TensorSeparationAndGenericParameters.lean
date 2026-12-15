/- Reading edition
Uses dual linear forms to lift separation by field-valued points to tensor products and
constructs a localized polynomial algebra parametrizing two units and two arbitrary
elements.
-/

module
public import Mathlib

@[expose] public section

open scoped TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RegularElements
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def SeparatedByPoints (K P : Type) [Field K] [CommRing P] [Algebra K P] : Prop :=
  ∀ p : P, (∀ φ : P →ₐ[K] K, φ p = 0) → p = 0

def push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)

@[simp] theorem push_tmul (φ : P →ₐ[K] R) (p : P) (a : A) : push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl

section Contract
variable {M : Type} [AddCommGroup M] [Module K M]

def cycleContraction (P : Type) [CommRing P] [Algebra K P] (f : Module.Dual K M) : P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f

@[simp] theorem contract_tmul (f : Module.Dual K M) (p : P) (x : M) : cycleContraction P f (p ⊗ₜ x) = f x • p := by
  simp [cycleContraction]

theorem eq_zero_of_contract_eq_zero {z : P ⊗[K] M} (h : ∀ f : Module.Dual K M, cycleContraction P f z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K M
  refine (Algebra.TensorProduct.basis P b).forall_coord_eq_zero_iff.mp fun i => ?_
  rw [← h (b.coord i)]
  clear h
  induction z with
  | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
  | add u v hu hWitness => simp only [map_add, hu, hWitness]
end Contract

theorem contract_push (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    cycleContraction R f (push A φ z) = φ (cycleContraction P f z) := by
  induction z with
  | tmul p a => simp
  | add u v hu hWitness => simp only [map_add, hu, hWitness]

theorem SeparatedByPoints.ext (hP : SeparatedByPoints K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  refine sub_eq_zero.mp (eq_zero_of_contract_eq_zero fun f => hP _ fun φ => ?_)
  rw [← contract_push, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem den_ne_zero2 : den K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev GeneralPosition2 (K : Type) [Field K] : Type := Localization.Away (den K)

def trivialAbelianVariety (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : GeneralPosition2 K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x)
    (by rintro ⟨_, n, rfl⟩; simpa [den] using h.pow n)

theorem specialize_algebraMap (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    trivialAbelianVariety x h (algebraMap _ (GeneralPosition2 K) p) = MvPolynomial.aeval x p := by
  simp [trivialAbelianVariety]

theorem separatedByPoints_generic [Infinite K] : SeparatedByPoints K (GeneralPosition2 K) := by
  intro p hp
  obtain ⟨⟨q, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (den K)) p
  dsimp only at hp
  suffices q = 0 by simp [this]
  refine mul_left_cancel₀ den_ne_zero2 (MvPolynomial.funext fun x => ?_)
  by_cases hx : x 0 * x 1 = 0
  · simp [den, hx]
  have e := congrArg (trivialAbelianVariety x (isUnit_iff_ne_zero.mpr hx)) (IsLocalization.mk'_spec (GeneralPosition2 K) q
    ⟨den K ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, hp, zero_mul, specialize_algebraMap] at e
  have hq : MvPolynomial.eval x q = 0 := e.symm
  simp [hq]

theorem exists_limit_of_approx (s t : Rˣ) (a b : R) : ∃ (φ : GeneralPosition2 K →ₐ[K] R) (s' t' : (GeneralPosition2 K)ˣ) (a' b' : GeneralPosition2 K),
    Units.map (φ : GeneralPosition2 K →* R) s' = s ∧ Units.map (φ : GeneralPosition2 K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (GeneralPosition2 K) (.X 0) *
      algebraMap (MvPolynomial (Fin 4) K) (GeneralPosition2 K) (.X 1)) := by
    simpa [den] using IsLocalization.Away.algebraMap_isUnit (S := GeneralPosition2 K) (den K)
  refine ⟨trivialAbelianVariety ![(s : R), t, a, b] (s * t).isUnit, (isUnit_of_mul_isUnit_left hu).unit,
    (isUnit_of_mul_isUnit_right hu).unit, algebraMap (MvPolynomial (Fin 4) K) _ (.X 2),
    algebraMap (MvPolynomial (Fin 4) K) _ (.X 3), ?_, ?_, ?_, ?_⟩
  all_goals try (ext; simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec])
  all_goals exact (specialize_algebraMap (K := K) _ _ (.X _)).trans (MvPolynomial.aeval_X _ _)
end AuxiliaryTheory.PrimeCoordinates.RegularElements
