/- Reading edition
Proves the relation product transfer reduction from homogenization, substitution,
coefficient and exact-weight laws, by unpacking products of relation-space elements.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements
import P.Arithmetic.S.ScaledWeightsAndRelationProductTransfer

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2 ConstantTuple2.CoverStage ArithmeticCore.E.PositivelyHomogeneous.Factorization2
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist stageCount ackermannBound2 hSecondCoord extendedWeight HeightNormalization scaledSubstitution scaledWeightExact scaledWeightAtMost dehomogenize6 HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds WittMulSupportWeights degreeBudget2 truncatedInversePow unitShiftedVariables)

theorem assemble_lifted_relation_bounds : RelationProductTransferReduction := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn hParam τ u p _ ρ E hτ hρ
  rintro _ ⟨B, hBMem, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (PrimeCoordinates.PrimeFieldClosure p)
  have hFamily := fun l => ArithmeticCore.E.PositivelyHomogeneous.HeightTransferBounds.hLamSqBound (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, hDA⟩ := (hΦ ι Unit (m + 1) s k hn τ p (PrimeCoordinates.PrimeFieldClosure p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hFamily l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (Nat.cast_nonneg _))
        simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_triangular_factorization (r := wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (PrimeCoordinates.PrimeFieldClosure p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have hBudgetLe : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ degreeBudget2 (m + 1) k := by
    have hPowLeFive : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := hPowLeFive 4 (by norm_num)
    have h3 := hPowLeFive 3 (by norm_num)
    have h4 := hPowLeFive 1 (by norm_num)
    rw [degreeBudget2, stageCount]
    nlinarith
  have hTwoKLe : 2 * k ≤ hSecondCoord k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [hSecondCoord]
    omega
  generalize scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hDA phi ⊢
  generalize hz : (Sum.elim (fun i => truncatedInversePow (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (E i))
    fun i => WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
      (wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRelationFamily4 p (m + 1) ρ) B) = ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => wittVariables p (fun _ : κ ⊕ κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (.inl i) *
        wittVariables p (fun _ : κ ⊕ κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (.inr i)) B) := by
    rw [ev_map_eq, ev_map_eq]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) B
    have t := fun y => truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) (m + 1))
          (weightedHomogenize2 (s := s) (ackermannBound2 (m + 1) k τ) (E i) (ρ i))) :=
      WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [CoordinateFamily.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZMem⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weightAtMost p _ _ (extendedWeight (m + 1) k τ) (degreeBudget2 (m + 1) k) ∧ HeightNormalization p _ (m + 1) k hn τ (degreeBudget2 (m + 1) k) (X * Φ A) ∈
        relationSpace p _ (m + 1) (hSecondCoord k) (wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u)) *
          weightAtMost p _ _ 1 (2 * (degreeBudget2 (m + 1) k : ℝ)) :=
    ⟨(weightAtMost p _ _ (extendedWeight (m + 1) k τ) (degreeBudget2 (m + 1) k) ⊓
      (relationSpace p _ (m + 1) (hSecondCoord k) (wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u)) *
        weightAtMost p _ _ 1 (2 * (degreeBudget2 (m + 1) k : ℝ))).comap ({
          toFun := HeightNormalization p _ (m + 1) k hn τ (degreeBudget2 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeCoordinates.PrimeFieldClosure p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZMem, e]
  refine CoverStage.map_mem_of_support_monomials_mem2 _ fun a ha => ?_
  have lo := mem_weightedDegGeOne.1 (eval_pairProduct_mem_weights hBMem).1 a ha
  have hi := mem_weightAtMost_iff.1 (eval_pairProduct_mem_weights hBMem).2 a ha
  obtain ⟨N, β, a', e1, e2, hDualPairing, hFactorEq, hFactorBound, hFactorRest⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 hFactorEq).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have hMulLe := mul_le_mul_of_nonneg_left hi m0
  have hCastLe := (Nat.cast_le (α := ℝ)).2 hBudgetLe
  have hCubicTermNonneg : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have hMKNonneg : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 hMulLe hCastLe dA hDA hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * degreeBudget2 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ degreeBudget2 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have hNPrimeEq : (N' : ℝ) / (p : ℝ) ^ m = degreeBudget2 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have hE2App := dehomogenize_mem_scaledWeightAtMost e2
  have hBetaPhiMem : β * Φ A ∈ weightAtMost p _ _ (extendedWeight (m + 1) k τ) (N' / (p : ℝ) ^ m) := weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost hFactorBound dA)
  rw [hZMem, e1, mul_assoc]
  refine ⟨weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost (mem_scaledWeightAtMost_iff.1 hE2App) hBetaPhiMem), ?_⟩
  rw [HeightNormalization, Nat.add_sub_cancel, hN', (law N N' _ _).1 hE2App (mem_scaledWeightAtMost_iff.2 hBetaPhiMem), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_weightedDegGeOne.2 fun x hx => ?_, mem_weightAtMost_iff.2 fun x hx => ?_⟩, rfl⟩
    (weightAtMost_mono5 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_weightAtMost hFactorRest hDA)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), hDualPairing]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), hDualPairing]
    refine ((indexWeight_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast hTwoKLe)
    unfold indicatorWeight2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous
