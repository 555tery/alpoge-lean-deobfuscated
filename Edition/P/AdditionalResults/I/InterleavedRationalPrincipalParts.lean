/- Reading edition
Interleaves weighted sums over a subspace and its orthogonal complement, then uses
rational approximation and duality to construct finitely supported principal parts with
controlled coefficients.
-/

module
public import P.AdditionalResults.M.MatrixFourierDualityOnImaginaryAxis
public import P.Consequences.M.MatrixPrincipalPartSymmetryPart2
public import P.Consequences.R.RationalApproximationAndAuxiliaryBounds

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.hKPow
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def determinantIndicator (S : ModMatrix p → Prop) (m : ℕ) : ℕ × ModMatrix p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem determinantIndicator_apply (S : ModMatrix p → Prop) (k m : ℕ) (X : ModMatrix p) :
    determinantIndicator S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [determinantIndicator, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem sum_entries_eq_eval_indicator {lam : (ℕ × ModMatrix p →₀ ℚ) →ₗ[ℚ] ℚ}
    (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) (S : ModMatrix p → Prop) (m : ℕ) :
    (∑ X, if S X then dualCoeff lam m X else 0) = ((lam (determinantIndicator S m) : ℝ) : ℂ) := by
  rw [determinantIndicator, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', dualCoeff]
  · have := hLamBound _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, dualCoeff, this]

def subspaceIndicatorTerm (U : Sub p) (j : ℕ) : ℕ × ModMatrix p →₀ ℚ :=
  if j % 2 = 0 then determinantIndicator (· ∈ U) (j / 2 + 1) else determinantIndicator (OrthogonalToSubspace U) (j / 2 + 1)
def interleavedWeight (p i y j : ℕ) : ℝ := if j % 2 = 0 then haMem2 y (j / 2 + 1) else dualWeight p i y (j / 2 + 1)

theorem interleaved_indicator_even (U : Sub p) (k : ℕ) : subspaceIndicatorTerm U (2 * k) =
    determinantIndicator (· ∈ U) (k + 1) := by simp [subspaceIndicatorTerm]
theorem interleaved_indicator_odd (U : Sub p) (k : ℕ) : subspaceIndicatorTerm U (2 * k + 1) =
    determinantIndicator (OrthogonalToSubspace U) (k + 1) := by
  rw [subspaceIndicatorTerm, ite_eq_right (by omega)]; congr 1; omega
theorem interleaved_weight_even (p i y k : ℕ) : interleavedWeight p i y (2 * k) = haMem2 y (k + 1) := by simp [interleavedWeight]
theorem interleaved_weight_odd (p i y k : ℕ) : interleavedWeight p i y (2 * k + 1) = dualWeight p i y (k + 1) := by
  rw [interleavedWeight, ite_eq_right (by omega)]; congr 1; omega

theorem has_sum_interleaved_evaluation {lam : (ℕ × ModMatrix p →₀ ℚ) →ₗ[ℚ] ℚ}
    (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) {G : ModMatrix p → ℍ → ℂ}
    (hG : IsDualWeightTwoMatrixForm G (dualCoeff lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => interleavedWeight p i y j * (lam (subspaceIndicatorTerm U j) : ℝ))
      (-(lam (determinantIndicator (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • determinantIndicator (OrthogonalToSubspace U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := hasSum_neg_of_dualForm hG hi hy hU
  simp only [sum_entries_eq_eval_indicator hLamBound] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((interleavedWeight p i y j * (lam (subspaceIndicatorTerm U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [interleaved_indicator_even, interleaved_weight_even, Complex.ofReal_mul] using h1)
    (by simpa only [interleaved_indicator_odd, interleaved_weight_odd, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [haMem2, dualWeight]
  ring

theorem sum_range_twice_eq_even_add_odd {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem exists_modular_form_with_principal_part (hL : MatrixFourierIdentities) (hT : RationalWeightApproximation)
    [FiniteDimensional ℚ (MatrixPrincipalPartQuotient p)]
    (hDual : ∀ lam : (ℕ × ModMatrix p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) →
      ∃ G, IsDualWeightTwoMatrixForm G (dualCoeff lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (haMem2 y m / 2 ≤ a m ∧ a m ≤ 2 * haMem2 y m) ∧
        dualWeight p i y m / 2 ≤ b m ∧ b m ≤ 2 * dualWeight p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if OrthogonalToSubspace U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p).mkQ
  have hpos : ∀ j, 0 < interleavedWeight p i y j := fun j => by
    unfold interleavedWeight haMem2 dualWeight
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → MatrixPrincipalPartQuotient p)
    (fun U => mk (determinantIndicator (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • determinantIndicator
        (OrthogonalToSubspace U.1) 0)) (fun j U => mk (subspaceIndicatorTerm U.1 j))
    (interleavedWeight p i y) hpos (fun f => by
      have e : ∀ v : I → MatrixPrincipalPartQuotient p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => MatrixPrincipalPartQuotient p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := hDual _ hLamBound
      exact has_sum_interleaved_evaluation hLamBound hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [interleaved_weight_even] at h1 h3
    rw [interleaved_weight_odd] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × ModMatrix p →₀ ℚ := determinantIndicator (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • determinantIndicator
      (OrthogonalToSubspace U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • determinantIndicator (· ∈ U) (k + 1) + w (2 * k + 1) •
          determinantIndicator (OrthogonalToSubspace U) (k + 1)) with hP
    have hmem : P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, sum_range_twice_eq_even_add_odd] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, interleaved_indicator_even, interleaved_indicator_odd, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have hDetAux4 : ∀ X : ModMatrix p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, hFP⟩ := exists_realization_of_even_det_support hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, determinantIndicator_apply, hDetAux4,
          is_ortho_neg_iff, neg_mem_iff])
      (fun m X hNonzero => by
        by_contra hc
        apply hNonzero
        simp [hP, determinantIndicator_apply, hc]) hmem
    refine ⟨F, P, hF, hFP, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, determinantIndicator_apply, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : OrthogonalToSubspace U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end LargeGaloisImages.hKPow
