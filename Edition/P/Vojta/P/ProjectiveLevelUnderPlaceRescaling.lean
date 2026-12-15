/- Reading edition
Shows place norms are multiplicative on powers, and that a projective level bound
transfers to new data when witnesses lift after scaling, at the cost of a sum of log place
norms.
-/

module
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.FirstIntegralVolumeAssembly
open Matrix ArithmeticCore.V.AbcCriteria
open Fintype (card)

private theorem place_norm_mul5 (w : Option Nat.Primes) (x y : ℚ) : placeNorm w (x * y) = placeNorm w x * placeNorm w y := by
  cases w with
  | none => simp [placeNorm, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [placeNorm, padicNorm.mul]

private theorem place_norm_one (w : Option Nat.Primes) : placeNorm w 1 = 1 := by
  cases w with
  | none => simp [placeNorm]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [placeNorm]

private theorem placeNorm_pow (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : placeNorm w (x ^ n) = placeNorm w x ^ n := by
  induction n with
  | zero => simp [place_norm_one]
  | succ n ih => rw [pow_succ, place_norm_mul5, ih, pow_succ]

private theorem place_norm_pos_of_ne_zero2 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < placeNorm w x := by
  cases w with
  | none => simpa [placeNorm] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [placeNorm] using h

theorem matrix_bound_antitone3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : DeterminantDecayBound x V U G) :
        DeterminantDecayBound x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem projective_level_of_scaled_lift {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), WittCoeffFiltrationBound2 w 1 x' (y ᵥ* U') → ∃ y' : κ →
        ℚ, WittCoeffFiltrationBound2 w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : DeterminantDecayBound x V U G) : DeterminantDecayBound x' (emptyRowMatrix ι') U' (G + card β * ∑ᶠ w,
        Real.log (placeNorm w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (placeNorm w (c w)) with hl
  have hFinite30 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, place_norm_one, Real.log_one]
  have hSuppFin : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    hFinite30.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union hSuppFin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hSuppFin, ← mul_finsum]
    linarith
  · intro w C' C hC
    have hAction4 : ∀ a, WittCoeffFiltrationBound2 w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * emptyRowMatrix ι' + C * U') a = C a ᵥ* U' := by
        simp [emptyRowMatrix]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (hAction4 a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, place_norm_mul5, placeNorm_pow] at key
    have hpos : 0 < placeNorm w (c w) ^ card β := pow_pos (place_norm_pos_of_ne_zero2 w (hc w)) _
    have hExp : placeNorm w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [hExp] at key
    show placeNorm w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (placeNorm w C.det)]

end ArithmeticCore.V.AtlasAssembly.FirstIntegralVolumeAssembly
