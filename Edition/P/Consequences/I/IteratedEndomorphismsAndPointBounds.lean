/- Reading edition
Proves that an endomorphism preserving and reflecting subgroup membership does so under
iteration and combines several point and matrix estimates through two growth lifts.
-/

module
public import P.Consequences.E.EndomorphismPolynomialReduction
public import P.Consequences.A.ArithmeticActionPeriodicRepresentative

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace FramePeriodReduction

theorem mem_iff_pow_endomorphism_mem {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end FramePeriodReduction

open FramePeriodReduction in
theorem combine_iterated_endomorphism_bounds : FramePeriodReduction := by
  intro hUsesSteps hGenus G G' G'' hIndexJ hJ' hT hGEstimate hCut hRpowLe hMLe4 hCurveAux S g θ hS Ω _ _ _ _
      _ _ P o ξ T Ψ σ Φ x w hSigmaImage hΦ hΦs
    hxw hgen hAevalZero15
  have hH : ∀ b, b ∈ Ψ.H ↔ S.act2 σ b ∈ Ψ.H := fun b => (Ψ.has_finite_field_model σ hSigmaImage b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := exists_poly_coeff_zero_ne_zero (S.act2 σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, hNBound2, hq⟩ := exists_periodic_rep_mod_subgroup hUsesSteps hGenus hIndexJ hJ' hT
      hGEstimate hCut hRpowLe hMLe4 hCurveAux S g θ hS Ω P
    o ξ T Ψ σ hSigmaImage Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x hAevalZero15)
  obtain ⟨c, hc⟩ := hNBound2
  have hMBound3 : (S.act2 σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have hUnfold := (mem_iff_pow_endomorphism_mem (S.act2 σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.act2 σ ^ (G'' g).factorial) x - x =
      (S.act2 σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, hMBound3]
    abel
  rw [key]
  exact Ψ.H.sub_mem hUnfold hxq

end ArithmeticResults.LogCotangent2
