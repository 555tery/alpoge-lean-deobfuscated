/- Reading edition
Rewrites the specialized sphere system ideal as a sphere plus a plane curve, proves the
sphere polynomial irreducible, and deduces the fibre quotient has Krull dimension at most
one.
-/

module
public import P.Arithmetic.S.SphereCapCountingSetup
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open MvPolynomial ArithmeticCore.IntegralPointCounting2.CellDecomposition

namespace FibreDimLeOne

def spherePoly (m : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (m : ℚ)

def coordPerm (c : Fin 3) : Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 2, 1], ![0, 1, 2]] c

def dependent (c : Fin 3) (x₀ : Fin 3 → ℤ) : Fin 9 → MvPolynomial (Fin 3) ℚ :=
  let y : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => X (coordPerm c i)
  ![y 0 - C (x₀ 0 : ℚ), y 1 - C (x₀ 1 : ℚ), y 2 - C (x₀ 2 : ℚ), y 0 + 1, y 1 + 1, y 2 + 1,
    y 0 - C (x₀ 0 : ℚ) + 1, y 1 - C (x₀ 1 : ℚ) + 1, y 2 - C (x₀ 2 : ℚ) + 1]

theorem sphere_specialized_eq (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (paramPoint m x₀ j)) X) (sphereSystem c 0)) =
      (rename (Fin.castAdd 9) (spherePoly m) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> simp [sphereSystem, chartCoordinateIndex, spherePoly, paramPoint] <;> ring!

theorem linear_specialized_eq (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (j : Fin 9) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (paramPoint m x₀ j)) X) (sphereSystem c j.succ)) =
      (X (Fin.natAdd 3 j) - rename (Fin.castAdd 9) (dependent c x₀ j) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> fin_cases j <;> simp [sphereSystem, chartCoordinateIndex, dependent, coordPerm, paramPoint] <;> ring!

theorem rename_curve_eq (H : MvPolynomial (Fin 2) ℚ) :
    rename (fun a => finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin 10)) H =
      (rename (Fin.castAdd 9) (rename (Fin.castAdd 1) H) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  rw [rename_rename]
  congr 1

theorem fibre_ideal_span_eq (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ) :
    Ideal.span (restrictedCellEquations (sphereSystem c) (paramPoint m x₀) H) =
      graphIdeal (Ideal.span {spherePoly m} ⊔ Ideal.span {rename (Fin.castAdd 1) H}) (dependent c x₀) := by
  unfold graphIdeal
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, rename_curve_eq]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · induction i using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [sphere_specialized_eq]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      | succ j =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [linear_specialized_eq]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)) (Ideal.span_le.mpr ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← sphere_specialized_eq c m x₀]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← rename_curve_eq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← linear_specialized_eq c m x₀ j]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩)

def sphereVarEquiv : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 2)).trans (finSuccEquiv ℚ 2)

theorem sphereVarEquiv_C (q : ℚ) : sphereVarEquiv (C q) = Polynomial.C (C q) := by
  have h := sphereVarEquiv.commutes q
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h

theorem sphereVarEquiv_X (i : Fin 3) : sphereVarEquiv (X i) = finSuccEquiv ℚ 2 (X (Equiv.swap 0 2 i)) := by
  rw [sphereVarEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]

theorem sphereVarEquiv_spherePoly (m : ℕ) : sphereVarEquiv (spherePoly m) =
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ)) := by
  have h0 : sphereVarEquiv (X 0) = Polynomial.C (X 1) := by
    rw [sphereVarEquiv_X, Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have h1 : sphereVarEquiv (X 1) = Polynomial.C (X 0) := by
    rw [sphereVarEquiv_X, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
      finSuccEquiv_X_succ]
  have h2 : sphereVarEquiv (X 2) = Polynomial.X := by
    rw [sphereVarEquiv_X, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  rw [spherePoly, map_sub, map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, sphereVarEquiv_C]
  simp only [map_sub, map_add, map_pow]
  ring

theorem sphereVarEquiv_rename_curve (H : MvPolynomial (Fin 2) ℚ) :
    sphereVarEquiv (rename (Fin.castAdd 1) H) = Polynomial.C (rename (Equiv.swap 0 1) H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, sphereVarEquiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.C_add]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp, map_mul, rename_X, Polynomial.C_mul, sphereVarEquiv_X]
    congr 1
    match i with
    | 0 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 0) = Fin.succ 1 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_left]
    | 1 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 1) = Fin.succ 0 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_right]

theorem curve_not_mem_sphere_span (m : ℕ) (H : MvPolynomial (Fin 2) ℚ) (hH : H ≠ 0) :
    rename (Fin.castAdd 1) H ∉ Ideal.span {spherePoly m} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  have h := map_dvd sphereVarEquiv hdvd
  rw [sphereVarEquiv_spherePoly, sphereVarEquiv_rename_curve] at h
  have hNonzero : Polynomial.C (rename (Equiv.swap (0 : Fin 2) 1) H) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, map_eq_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)]
    exact hH
  have hdeg := Polynomial.natDegree_le_of_dvd h hNonzero
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at hdeg
  omega

theorem spherePoly_irreducible (m : ℕ) : Irreducible (spherePoly m) := by
  refine (MulEquiv.irreducible_iff sphereVarEquiv).mp ?_
  rw [sphereVarEquiv_spherePoly]
  have hmonic := Polynomial.monic_X_pow_add_C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ) : MvPolynomial (Fin 2) ℚ) two_ne_zero
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [Polynomial.natDegree_X_pow_add_C])
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have h := congrArg (MvPolynomial.eval ![(m : ℚ) + 1, 0]) hr
  simp only [map_add, map_sub, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (MvPolynomial.eval ![(m : ℚ) + 1, 0] r), (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]

end FibreDimLeOne

open FibreDimLeOne in
theorem fibre_dim_le_one_holds (drop : hypersurfaceSectionDimDrop) (curve_regime_input : IrreducibleHypersurfaceDimension)
    (graph : GraphIdealPrimeAndDimension) : FibreDimLeOne := by
  intro c m x₀ H hH
  obtain ⟨hprime, hdim⟩ := curve_regime_input 3 (spherePoly m) (spherePoly_irreducible m)
  have hEstimate := drop 3 _ _ hprime (by rw [hdim]; norm_num) (curve_not_mem_sphere_span m H hH)
  rw [fibre_ideal_span_eq]
  exact (graph 3 9 _ (dependent c x₀)).2.trans_le hEstimate

end ArithmeticCore.IntegralPointCounting2.SphereCaps
