/- Reading edition
Bounds determinants of transformed rational bilinear pairings using local entry estimates,
with a factorial factor only at the archimedean place.
-/

module
public import P.Vojta.A.AdelicLogTangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.AbcCriteria
open Fintype (card)

namespace PairingDeterminantBound

def detPlaceFactor (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem det_place_factor_pos (n : ℕ) (w : Option Nat.Primes) : 0 < detPlaceFactor n w := by
  cases w <;> simp [detPlaceFactor, Nat.factorial_pos]

theorem log_det_place_factor_prime (n : ℕ) (q : Nat.Primes) : Real.log (detPlaceFactor n (some q)) = 0 := by
  simp [detPlaceFactor]

theorem nonarchimedean_det_le {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp

theorem placeNorm_det_le (hP : stages2.ProductFormulaProperties) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, placeNorm w (M i j) ≤ X) :
    placeNorm w M.det ≤ detPlaceFactor (card β) w * X ^ card β := by
  have hX' : ∀ i j, stages2.stageFactor w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [detPlaceFactor, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [detPlaceFactor] using nonarchimedean_det_le (hP.2.1 q) hX'

theorem row_mul_add_mul_eq_vecMul {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem congruence_entry_eq_pairing {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem det_sq_mul_pairing_det_le (hP : stages2.ProductFormulaProperties) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', WittCoeffFiltrationBound2 w 1 x (c ᵥ* V + y ᵥ* U) → WittCoeffFiltrationBound2 w 1 x (c' ᵥ* V + y' ᵥ* U) →
      placeNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, WittCoeffFiltrationBound2 w 1 x ((C' * V + C * U) a)) :
    placeNorm w C.det ^ 2 * placeNorm w B.det ≤ detPlaceFactor (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', placeNorm w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [congruence_entry_eq_pairing]
    exact hs _ _ _ _ (row_mul_add_mul_eq_vecMul V U C' C a ▸ hC a) (row_mul_add_mul_eq_vecMul V U C' C a' ▸ hC a')
  have h := placeNorm_det_le hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end PairingDeterminantBound

open PairingDeterminantBound in
theorem assemble_pairing_determinant_bound : PairingDeterminantBound := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, hP2, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (placeNorm w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (detPlaceFactor n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (log_det_place_factor_prime n q) hw
  have hFinsumEq : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact log_det_place_factor_prime n q]
    simp [K, detPlaceFactor]
  have hLogFactLe : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have hFiniteSupportSub : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib hFiniteSupportSub hK, finsum_sub_distrib hnb hL, ← mul_finsum, hP2, hFinsumEq]
    nlinarith
  · intro w C' C hC
    show placeNorm w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (placeNorm w B.det) + Real.log (detPlaceFactor n w))))
    by_cases hDetZero6 : C.det = 0
    · rw [hDetZero6, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < placeNorm w C.det := by rw [← hP.1]; exact (stages2.stageFactor w).pos hDetZero6
    have hE : 0 < placeNorm w B.det := by rw [← hP.1]; exact (stages2.stageFactor w).pos hB
    have hk := det_place_factor_pos n w
    have hLogBound := Real.log_le_log (by positivity) (det_sq_mul_pairing_det_le hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at hLogBound
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at hLogBound
    calc placeNorm w C.det = Real.exp (Real.log (placeNorm w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at hLogBound ⊢; linarith)

end ArithmeticCore.V.AtlasAssembly
