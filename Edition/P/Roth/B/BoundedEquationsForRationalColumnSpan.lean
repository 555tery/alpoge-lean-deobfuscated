/- Reading edition
Uses a maximal nonzero minor to construct bounded integer linear equations characterizing
the integer vectors in the rational column span of an integer matrix.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

open Matrix

variable {L D : ℕ}

private def alternatingMinorSum {α : Type*} [CommRing α] {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (importedIteratedJumpAckermannBound i) * (N i : α)

private def augmentedMinorMatrix (C' : Fin L → Fin D → ℤ) {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (importedIteratedJumpAckermannBound i)) (fun j' => C' (importedIteratedJumpAckermannBound i) (S j')) j

private def rowDeletedMinor (C' : Fin L → Fin D → ℤ) {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (importedIteratedJumpAckermannBound (i.succAbove a)) (S b)).det

private def HasNonzeroMinor (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem augmented_det_eq_alternating_sum (C' : Fin L → Fin D → ℤ) {k : ℕ} (importedIteratedJumpAckermannBound :
    Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (augmentedMinorMatrix C' importedIteratedJumpAckermannBound S w).det =
        alternatingMinorSum importedIteratedJumpAckermannBound
        (rowDeletedMinor C' importedIteratedJumpAckermannBound S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (augmentedMinorMatrix C' importedIteratedJumpAckermannBound S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (importedIteratedJumpAckermannBound (i.succAbove a)) (S b) := by
    ext a b
    simp [augmentedMinorMatrix]
  rw [h]
  simp [augmentedMinorMatrix, rowDeletedMinor]

private theorem sum_basis_det_mul_eq_alternating_sum (C' : Fin L → Fin D →
    ℤ) {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (augmentedMinorMatrix C' importedIteratedJumpAckermannBound S (Pi.single r 1)).det * w r =
      alternatingMinorSum importedIteratedJumpAckermannBound (rowDeletedMinor C' importedIteratedJumpAckermannBound S) w := by
  simp only [augmented_det_eq_alternating_sum, alternatingMinorSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem abs_augmented_basis_det_le (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(augmentedMinorMatrix C' importedIteratedJumpAckermannBound S (Pi.single r 1)).det| ≤ minorDeterminantBound L H := by
  by_cases hinj : Function.Injective importedIteratedJumpAckermannBound
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective importedIteratedJumpAckermannBound hinj
    have hEntryBound : ∀ i j, AbsoluteValue.abs (augmentedMinorMatrix C' importedIteratedJumpAckermannBound S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [augmentedMinorMatrix, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [augmentedMinorMatrix, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (importedIteratedJumpAckermannBound i) (S j)]
    have hDetAux4 := det_le hEntryBound
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hDetAux4
    refine hDetAux4.trans ?_
    simp only [minorDeterminantBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, hNonzero⟩ : ∃ i j, importedIteratedJumpAckermannBound i = importedIteratedJumpAckermannBound j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hNonzero⟩ := hinj
      exact ⟨i, j, hij, hNonzero⟩
    rw [det_zero_of_row_eq hNonzero (by funext b; simp [augmentedMinorMatrix, hij])]
    simp

private theorem row_injective_of_minor_det_ne_zero {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' haLePrime
  by_contra hNonzero
  exact h (det_zero_of_row_eq hNonzero (by funext b; simp [haLePrime]))

private theorem exists_maximal_nonzero_minor (C' : Fin L → Fin D → ℤ) :
    ∃ k, HasNonzeroMinor C' k ∧ ¬ HasNonzeroMinor C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have imported_bound_spec : ∀ k, HasNonzeroMinor C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := imported_bound_spec (L + 1)
  have := Fintype.card_le_of_injective R (row_injective_of_minor_det_ne_zero h)
  simp at this

private theorem rat_cast_alternating_minor_sum {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((alternatingMinorSum importedIteratedJumpAckermannBound N x : ℤ) : ℚ) =
        alternatingMinorSum importedIteratedJumpAckermannBound N fun r => (x r : ℚ) := by
  simp [alternatingMinorSum]

private theorem alternating_minor_sum_sub {α : Type*} [CommRing α] {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    alternatingMinorSum importedIteratedJumpAckermannBound N (fun r => x r - y r) =
        alternatingMinorSum importedIteratedJumpAckermannBound N x -
        alternatingMinorSum importedIteratedJumpAckermannBound N y := by
  simp only [alternatingMinorSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem alternating_minor_sum_mul_vec {α : Type*} [CommRing α] {k : ℕ} (importedIteratedJumpAckermannBound : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    alternatingMinorSum importedIteratedJumpAckermannBound N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * alternatingMinorSum importedIteratedJumpAckermannBound N (fun r => A r d) := by
  simp only [alternatingMinorSum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem alternating_minor_sum_of_tail_zero {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    alternatingMinorSum (vecCons l R) N x = x l * N 0 := by
  simp [alternatingMinorSum, Fin.sum_univ_succ, hx]

theorem bounded_equations_for_rat_column_span : BoundedRationalImageEquations := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := exists_maximal_nonzero_minor C'
  refine ⟨fun l r => (augmentedMinorMatrix C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => abs_augmented_basis_det_le C' hC _ S r, fun v => ?_⟩
  simp only [sum_basis_det_mul_eq_alternating_sum]
  have hcol : ∀ l d,
      alternatingMinorSum (vecCons l R) (rowDeletedMinor C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← augmented_det_eq_alternating_sum]
    by_contra hNonzero
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert hNonzero using 2
    ext i j
    cases j using Fin.cases <;> simp [augmentedMinorMatrix]
  have hSpan : ∀ l (t : Fin D → ℚ), alternatingMinorSum (vecCons l R) (rowDeletedMinor C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [alternating_minor_sum_mul_vec]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [rat_cast_alternating_minor_sum, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro hWitness
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have hDetB2 : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have hMapEq12 : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [hMapEq12] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetB2), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have huReal : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := alternating_minor_sum_of_tail_zero r R (rowDeletedMinor C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) huReal
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], alternating_minor_sum_sub, hSpan, ← rat_cast_alternating_minor_sum, hWitness r] at hul
    have hN : (rowDeletedMinor C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : rowDeletedMinor C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [rowDeletedMinor]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := hSpan l t
    have hWitness : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← hWitness, ← rat_cast_alternating_minor_sum] at h
    exact_mod_cast h

end ArithmeticCore.Roth2.Subspace2
