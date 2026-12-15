/- Reading edition
Basic properties of covolumes and slope bounds, including finite dimensionality from
orthonormal bases, empty frame volume one, zero covolume of the trivial space, and
monotonicity of slope bounds in the norm.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.CovolumeBasics

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem finite_dimensional_of_admissible {ν : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V} (h : HasGaloisOrthonormalBasis ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem exists_subspace_of_nonpos_degrees {ν : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, avgLogCovolume ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - avgLogCovolume ν W ∧ IsSlopeBounded ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = avgLogCovolume ν U + a * finrank Ω U}
  have hNonzero : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, avgLogCovolume ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hNonzero (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem volume_eq_one_of_rank_zero (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → determinantNorm Ω ν e = 1 := by
  rintro n e rfl
  simp [determinantNorm]

theorem degree_bot5 (hA : NormMeanDegreeAxioms) (hB : FunctionFieldBase L t) (ν : NormalizedPlace L t → V → ℝ≥0) :
    avgLogCovolume ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [volume_eq_one_of_rank_zero _ _ _ (finrank_bot Ω V), neg_log_one]
    rfl
  unfold avgLogCovolume
  rw [h]
  exact hM.linear2.map_zero10

theorem isSlopeBounded_of_norm_le (hA : NormMeanDegreeAxioms) (hB : FunctionFieldBase L t) {ν ν' : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : HasGaloisOrthonormalBasis ν W) (hν' : HasGaloisOrthonormalBasis ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : IsSlopeBounded ν W a) :
    IsSlopeBounded ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : mean2 (fun b => drop (ν b) (ν' b) W) ≤ mean2 (fun b => drop (ν b) (ν' b) W') := by
    refine hM.linear2.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).comparison10 (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v hWitness => by rw [one_mul]; exact hle b v hWitness)
    simpa [neg_log_one] using h
  linarith

theorem degree_le_finrank_mul_of_pointwise_bound (hA : NormMeanDegreeAxioms) (hB : FunctionFieldBase L t) {ν : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : HasGaloisOrthonormalBasis ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → vectorDegree ν v ≤ a) : avgLogCovolume ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := finite_dimensional_of_admissible hν
  by_cases hW : W = ⊥
  · subst hW
    rw [degree_bot5 hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → avgLogCovolume ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, hWitness, hNz2, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v hWitness hNz2]
    have h2 : avgLogCovolume ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end ArithmeticCore.ValuedFunctionFields.Pair.CovolumeBasics
