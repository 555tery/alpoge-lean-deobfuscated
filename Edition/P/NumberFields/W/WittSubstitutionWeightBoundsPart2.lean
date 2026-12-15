/- Reading edition
Uses filtered degree estimates to bound the weights of copied Frobenius lifts and
monomials evaluated on Witt polynomial families of bounded degree.
-/

import P.NumberFields.N.NullMembershipReductionStatementsPart2
import P.Arithmetic.W.WittSubstitutionWeightBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2

namespace CopyIndexWeightBounds
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem weight_filtration_witt_degree_bound_eval [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ →
    WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p) n T) γ m (u i))
    {P : MvPolynomial σ (ResidueClosureWittVectors p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) n T)
        (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  have hSupport : ∀ s : Finset σ, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      n) (PrimeCoordinates.PrimeFieldClosure p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  have hc : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      n) (PrimeCoordinates.PrimeFieldClosure p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittAuxiliary.C_mem_weightFiltration _ _
  refine (hc.mul (hSupport a.support)).mono (SevenSlotEmbedding.filtration_mono (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem ev_monomial_mem_weight_at_most3 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : WittMultiIndex (fun _ : κ => n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1) ∈
      weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) l) := fun l => by
    have h := genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (substitutedWittFamily p (m + 1) ρ c) := fun c => by
    have h := weight_filtration_witt_degree_bound_eval zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : PrimeCoordinates.PrimeFieldClosure p)) ∈ weightAtMost p (fun _ : κ =>
      m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (indexWeight p 1 B) := by
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hz hA

end CopyIndexWeightBounds

theorem copy_index_weight_bounds_hold : CopyIndexWeightBounds := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact copy_index_mem_weight_le (frobeniusLift_mem_weightAtMost3 hn _ h1)
  · intro B
    exact copy_index_mem_weight_le (CopyIndexWeightBounds.ev_monomial_mem_weight_at_most3 ρ hρ hn B)

end ArithmeticCore.NumberFields.PrimeSelectionBound
