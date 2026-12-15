/- Reading edition
Shows that divisor index weight is additive under integer combinations, that pole order
bounds scale under powers, and that a plane model with degree bound n forces genus at most
n².
-/

import P.Vojta.B.BivariateMonomialIndependence
import P.Vojta.D.DerivationsAndPlaceOrders

noncomputable section
namespace ArithmeticCore.Vojta.DivisorWeightGenus
open ValuedFunctionFields IntermediateField DivisorSpaces
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)

omit [IsCurveFunctionField k K] in
theorem index_weight_add_smul (a b : ℤ) (D1 D2 : Divisor2 k K) :
    Divisor2.indexWeight (a • D1 + b • D2) = a * D1.indexWeight + b * D2.indexWeight := by
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [IsCurveFunctionField k K] in
theorem index_weight_nonneg2 (D : Divisor2 k K) (h : 0 ≤ D) : 0 ≤ D.indexWeight :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem upper_tail_pow {P : Place5 k K} {a : ℤ} {f : K} (h : P.OrderAtLeast3 a f) (m : ℕ) :
    P.OrderAtLeast3 (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using upper_tail_zero_algebra_map L P 1
  | succ m ih =>
    rw [pow_succ]
    have := bounded_mul67 L ih h
    push_cast
    convert this using 2; ring

theorem genus_le_sq_of_plane_model {x y : K} (hP : degreeAxiomsHold) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : functionDegree k y ≤ n) : genus2 k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨ExponentVector, hExponentNonneg2, hXWeight, hxE⟩ := (hPl.le x (functionDegree k x)).mp le_rfl
  obtain ⟨inverseExponentialWeight, hYAdmissible, hYWeight, hP3⟩ := (hPl.le y (functionDegree k y)).mp le_rfl
  have hIndexLeWeight : functionDegree k x ≤ ExponentVector.indexWeight.toNat :=
    (hPl.le x _).mpr ⟨ExponentVector, hExponentNonneg2, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with hNSpec
  set g := genus2 k K with hg
  have hYWeightNonneg : 0 ≤ inverseExponentialWeight.indexWeight := index_weight_nonneg2 inverseExponentialWeight hYAdmissible
  let E : Divisor2 k K := ((2 * g : ℕ) : ℤ) • ExponentVector + ((N : ℤ) - 1) • inverseExponentialWeight
  have hDegreeFormula2 : E.indexWeight = ((2 * g : ℕ) : ℤ) * ExponentVector.indexWeight + ((N : ℤ) - 1) * inverseExponentialWeight.indexWeight := index_weight_add_smul _ _ _ _
  have hESpec : ∀ P, E P = ((2 * g : ℕ) : ℤ) * ExponentVector P + ((N : ℤ) - 1) * inverseExponentialWeight P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ riemannRochSpace2 k E := by
    intro p
    rw [L.spaceMono k K]
    intro P
    have hx := (L.spaceMono k K ExponentVector x).mp hxE P
    have hy' := (L.spaceMono k K inverseExponentialWeight y).mp hP3 P
    have h1 := bounded_mul67 L (upper_tail_pow L hx p.1) (upper_tail_pow L hy' p.2)
    apply upper_tail_of_le3 L h1
    have a1 : 0 ≤ ExponentVector P := by simpa using Finsupp.le_def.mp hExponentNonneg2 P
    have a2 : 0 ≤ inverseExponentialWeight P := by simpa using Finsupp.le_def.mp hYAdmissible P
    have b1 : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have b2 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [hESpec]
    nlinarith
  have hli := (linearIndependent_monomial_basis L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.finiteDim k K E
  have hLinIndep : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : riemannRochSpace2 k E)) :=
    LinearIndependent.of_comp (riemannRochSpace2 k E).subtype hli
  have hcard := hLinIndep.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ ExponentVector.indexWeight := by omega
  have slotLabels : (1 : ℤ) ≤ N := by omega
  have hPowLe : 2 * (g : ℤ) - 2 < E.indexWeight := by
    rw [hDegreeFormula2]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ ExponentVector.indexWeight - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) hYWeightNonneg]
  have hRadius := L.weightData k K E hPowLe
  rw [hDegreeFormula2] at hRadius
  have c1 : (ExponentVector.indexWeight : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have finiteness_branch_of_auxiliary_results : (inverseExponentialWeight.indexWeight : ℤ) ≤ n := by omega
  have widthFactor : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (riemannRochSpace2 k E) := hcard
  zify at widthFactor
  push_cast at hRadius widthFactor ⊢
  nlinarith

end ArithmeticCore.Vojta.DivisorWeightGenus
