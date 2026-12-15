/- Reading edition
Builds derivations dual to a transcendence family with Jacobian factorization, chooses a
pivot subset giving integral coordinates for a finite set, and shows a rational relation
modulo the maximal ideal makes the determinant non-unit.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation

open Matrix

theorem exists_dual_derivations_jacobian_factor {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ} (τ : Fin p → K)
    (D₀ : Fin p → Derivation k K K) (u : Fin p → K) (hu : ∀ i, u i ≠ 0)
    (hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a) * D₀ a (u j))
    (Datum2 : Fin p → Derivation k K K) (hDerivDual : ∀ i j, Datum2 i (u j) = if i = j then u j else 0) :
    ∃ D : Fin p → Derivation k K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) ∧ logJacobian4 D u ≠ 0 ∧
      ∀ z, logJacobian4 D z = logJacobian4 D u * logJacobian4 Datum2 z := by
  set M : Matrix (Fin p) (Fin p) K := Matrix.of fun i b => Datum2 i (τ b) with hM
  set W : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => D₀ a (u i) / u i with hW
  have hMAux7 : M * W = 1 := by
    ext i j
    simp only [hM, hW, mul_apply, of_apply, one_apply]
    have := hE (Datum2 i) j
    rw [hDerivDual] at this
    simp_rw [mul_div_assoc', ← Finset.sum_div, ← this]
    split_ifs with h
    · subst h; exact div_self (hu i)
    · simp
  have hWRelation : W * M = 1 := _root_.mul_eq_one_comm.mp hMAux7
  have hsum : ∀ (c : Fin p → K) x, (∑ i, c i • Datum2 i : Derivation k K K) x = ∑ i, c i * Datum2 i x := by
    intro c x
    rw [show ((∑ i, c i • Datum2 i : Derivation k K K) : K → K) = ∑ i, c i • (Datum2 i : K → K) from
      (map_sum (Derivation.coeFnAddMonoidHom : Derivation k K K →+ (K → K)) _ _).trans (by simp [Derivation.coe_smul])]
    simp [Finset.sum_apply]
  have hJac : ∀ z, logJacobian4 (fun a => ∑ i, W a i • Datum2 i) z = W.det * logJacobian4 Datum2 z := by
    intro z
    rw [logJacobian4, logJacobian4, ← det_mul]
    congr 1
    ext a j
    simp only [of_apply, hsum, mul_apply, Finset.sum_div, mul_div_assoc]
  have hDetW : W.det ≠ 0 := by
    intro h
    have := congrArg det hWRelation
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hUnitAux : logJacobian4 Datum2 u = 1 := by
    rw [logJacobian4]
    convert det_one (n := Fin p) (R := K)
    ext i j
    simp only [of_apply, hDerivDual, one_apply]
    split_ifs with h
    · subst h; exact div_self (hu i)
    · simp
  refine ⟨fun a => ∑ i, W a i • Datum2 i, ?_, ?_, ?_⟩
  · intro a b
    have := congrFun (congrFun hWRelation a) b
    simp only [mul_apply, one_apply, hM, of_apply] at this
    simp only [hsum]
    exact this
  · rw [hJac, hUnitAux, mul_one]; exact hDetW
  · intro z
    rw [hJac, hJac, hUnitAux, mul_one]

theorem exists_pivot_with_integral_coords {L : Type} [Field L] (valRing3 : ValuationSubring L) {p : ℕ} (Y : Finset L)
    (g : L → Fin p → L) (h : ∃ u : Fin p → L, (∀ i, u i ∈ Y) ∧ (Matrix.of fun a i => g (u i) a).det ≠ 0) :
    ∃ u : Fin p → L, (∀ i, u i ∈ Y) ∧ (Matrix.of fun a i => g (u i) a).det ≠ 0 ∧
      ∀ y ∈ Y, ∃ e : Fin p → L, (∀ i, e i ∈ valRing3) ∧ g y = ∑ i, e i • g (u i) := by
  classical
  set G : (Fin p → L) → L := fun u => (Matrix.of fun a i => g (u i) a).det with hG
  set U := (Fintype.piFinset fun _ : Fin p => Y).filter fun u => G u ≠ 0 with hU
  have hNonzero : U.Nonempty := by
    obtain ⟨u, hu, hd⟩ := h
    exact ⟨u, by simp [hU, Fintype.mem_piFinset, hu, hG, hd]⟩
  obtain ⟨u, hFormula2, hmax⟩ := U.exists_max_image (fun u => valRing3.valuation (G u)) hNonzero
  simp only [hU, Finset.mem_filter, Fintype.mem_piFinset] at hFormula2
  obtain ⟨hFirstMem5, hu0⟩ := hFormula2
  refine ⟨u, hFirstMem5, hu0, fun y hy => ?_⟩
  set A : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (u i) a with hA
  refine ⟨fun i => A.cramer (g y) i / A.det, fun i => ?_, ?_⟩
  · rw [← valRing3.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simpa [hG] using hu0)))]
    have hc : A.cramer (g y) i = G (Function.update u i y) := by
      rw [cramer_apply, hG]
      congr 1
      ext a j
      by_cases hj : j = i
      · subst hj; simp [hA]
      · simp [hA, updateCol_ne hj, Function.update_of_ne hj]
    rw [hc]
    by_cases h0 : G (Function.update u i y) = 0
    · rw [h0, map_zero]; exact zero_le
    · apply hmax
      simp only [hU, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => ?_, h0⟩
      by_cases hj : j = i
      · subst hj; simpa using hy
      · simpa [Function.update_of_ne hj] using hFirstMem5 j
  · have hMapEq := mulVec_cramer A (g y)
    ext a
    have := congrFun hMapEq a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hA, of_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hd : A.det ≠ 0 := by simpa [hG] using hu0
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, eq_div_iff hd, mul_comm]
    rw [hA] at hd ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem det_valuation_lt_one_of_rational_relation {K : Type} [Field K] [CharZero K] (O : ValuationSubring K) (hQ : ∀ q : ℚ, (q : K) ∈ O) {p : ℕ}
    (A : Matrix (Fin p) (Fin p) K) (hA : ∀ i j, A i j ∈ O) (q : Fin p → ℚ) (hq : q ≠ 0)
    (h : ∀ j, O.valuation (∑ i, (q i : K) * A i j) < 1) : O.valuation A.det < 1 := by
  classical
  set π := IsLocalRing.residue O
  set A' : Matrix (Fin p) (Fin p) O := Matrix.of fun i j => ⟨A i j, hA i j⟩ with hA'
  have hDetAux4 : (A'.det : K) = A.det := by
    rw [show A = A'.map (O.subtype) by ext i j; simp [hA']]
    simpa using (RingHom.map_det O.subtype A')
  set q' : Fin p → IsLocalRing.ResidueField O := fun i => π ⟨q i, hQ (q i)⟩ with hq'
  have hqPos2 : q' ≠ 0 := by
    intro h0
    apply hq
    ext i
    have h1 := congrFun h0 i
    simp only [hq', Pi.zero_apply] at h1
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    by_contra hi
    have hi' : (q i : K) ≠ 0 := Rat.cast_ne_zero.mpr hi
    apply h1
    refine IsUnit.of_mul_eq_one (⟨((q i)⁻¹ : ℚ), hQ _⟩ : O) ?_
    ext
    show (q i : K) * (((q i)⁻¹ : ℚ) : K) = 1
    rw [Rat.cast_inv, mul_inv_cancel₀ hi']
  have hB : q' ᵥ* A'.map π = 0 := by
    ext j
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, hq']
    simp_rw [← map_mul]
    rw [← map_sum, IsLocalRing.residue_eq_zero_iff]
    rw [ValuationSubring.valuation_lt_one_iff]
    convert h j using 2
    simp [hA']
  have hd : (A'.map π).det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨q', hqPos2, hB⟩
  have h0 : π A'.det = 0 := by rw [RingHom.map_det]; exact hd
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  rw [← hDetAux4]
  exact (ValuationSubring.valuation_lt_one_iff O _).mp h0

theorem det_mem_valuation_subring10 {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (hA : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  set A' : Matrix (Fin p) (Fin p) O := Matrix.of fun i j => ⟨A i j, hA i j⟩ with hA'
  have : A = A'.map O.subtype := by ext i j; simp [hA']
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (A'.det).2

end ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation
