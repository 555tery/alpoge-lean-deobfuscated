/- Reading edition
Indexes distinguished branch labels and constructs chart and branch parameters realizing
prescribed equations, branch values, and numerators outside those labels.
-/

module
public import P.Arithmetic.L.LinearDescentForChartAtlasCertificates
public import P.Arithmetic.G.GlobalBranchNumeratorIdentities

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, hasGraphSizeBound (k o) (K o)] {σ : RectangleRepresentation}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.coefficientSpace → B[X][Y]}

namespace BranchSetup

abbrev BranchLabelIndex (β : BranchSetup σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.chartDegree2 * β.d)

def branchLabel (β : BranchSetup σ) : β.BranchLabelIndex → σ.coefficientSpace
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.mid2 i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.inner2 i e] j

structure HasEntropyCost (β : BranchSetup σ) : Prop where
  injective : Function.Injective β.branchLabel
  ne : ∀ c j l, β.branchLabel l ≠ σ.s c j

theorem exists_atlas_with_branch_data (β : BranchSetup σ) (hβ : β.BranchWeightBounds) (hDisjoint4 :
    β.HasEntropyCost) (h : σ.FibrewiseAtlas ev ξ υ G N)
    (hB : LinearDescent ev) (hN : ∀ s, TotalDegreeLE (σ.wt s * σ.chartDegree2 ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : IsFibrewiseUnramifiedOffBranch ev ξ π a) :
    ∃ (x : σ.ChartParameterIndex → B) (y : β.BranchParameterIndex → B), RectangleRepresentation.Core x ∧
        BranchParameterConditions y x ∧ RectangleRepresentation.equation2 x = G ∧
      (∀ s, s ∉ Set.range β.branchLabel → RectangleRepresentation.baseNumerator x s = N s) ∧ branchPolynomial y = π ∧ branchValue y = a ∧
      σ.FibrewiseAtlas ev ξ υ (RectangleRepresentation.equation2 x) (RectangleRepresentation.baseNumerator x) := by
  classical
  obtain ⟨u, hu, hInfBound2⟩ := h.exists_base_power_decomposition hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, hImage2, hfac, hBezout⟩ := β.exists_branch_identity_witnesses hβ h hB hπ hd ha
  let val : β.BranchLabelIndex → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have hVal2 : ∀ l, σ.IsGlobalNumerator ev ξ υ G (σ.wt (β.branchLabel l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [branchLabel, σ.infWeight j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.branchLabel val N with hN'
  have hExtendOnRange : ∀ l, N' (β.branchLabel l) = val l := fun l => hDisjoint4.injective.extend_apply _ _ l
  have hExtendOffRange : ∀ s, s ∉ Set.range β.branchLabel → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have hNBound3 : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    hExtendOffRange _ fun ⟨l, hl⟩ => hDisjoint4.ne c j l hl
  have hRelations3 : σ.FibrewiseAtlas ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [hNBound3]) fun s => ?_
    by_cases hs : s ∈ Set.range β.branchLabel
    · obtain ⟨l, rfl⟩ := hs
      simp only [RectangleRepresentation.sectionValue3, hExtendOnRange]
      exact (hVal2 l).2 o
    · simp only [RectangleRepresentation.sectionValue3, hExtendOffRange s hs]
      exact (h o).mem s
  have hdeg : ∀ s, TotalDegreeLE (σ.wt s * σ.chartDegree2 ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.branchLabel
    · obtain ⟨l, rfl⟩ := hs
      rw [hExtendOnRange]
      exact (hVal2 l).1
    · rw [hExtendOffRange s hs]
      exact hN s
  have hInfValue : ∀ j, N' (σ.inf j) = u j := fun j => hExtendOnRange (.inl j)
  have hinf : σ.infinityCoverCondition G N' := by
    simp only [RectangleRepresentation.infinityCoverCondition, hNBound3, hInfValue]
    exact hInfBound2
  obtain ⟨x, hx, hPairMem9, hxFamily⟩ := hRelations3.exists_core_with_equation_and_numerator hB hdeg hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.exists_right_inverse_of_forall_eval_ne_zero fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.BranchParameterIndex → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have hPolyBound4 : branchPolynomial y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have hValueAux4 : branchValue y = a := rfl
  have hEtaValue : N' β.eta = η := hExtendOnRange (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => hExtendOnRange (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => hExtendOnRange (.inr (.inr (.inr (1, i, e))))
  have hCofValue : ∀ i e, N' (β.inner2 i e) = E i e := fun i e => hExtendOnRange (.inr (.inr (.inr (2, i, e))))
  have hAValue : ∀ i, N' (β.mid2 i) = A i := fun i => hExtendOnRange (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, hPairMem9, fun s hs => ?_, hPolyBound4, hValueAux4, ?_⟩
  · change β.BranchIdentities (RectangleRepresentation.equation2 x σ.baseChart) (RectangleRepresentation.baseNumerator x)
      (branchPolynomial y) (branchValue y)
    rw [hPairMem9, hxFamily, hPolyBound4, hValueAux4]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [hNBound3, hEtaValue]
      exact hImage2
    · rw [htop, hbot, hEtaValue]
      exact hfac i e
    · simp only [hNBound3, hAValue, hCofValue, htop, hbot]
      exact hBezout i
  · rw [hxFamily]
    exact hExtendOffRange s hs
  · rw [hPairMem9, hxFamily]
    exact hRelations3

end BranchSetup

end ArithmeticCore.FrobeniusProjectiveFiltration
