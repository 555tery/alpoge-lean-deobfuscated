/- Reading edition
Shows the empty frame has volume one and the drop at the zero subspace vanishes, then
combines logarithmic volume estimates to bound the volume change under a linear map with
controlled norm growth.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal

namespace VolumeDrop

theorem volume_of_empty_frame {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : determinantNorm Ω ν e = 1 := by
  subst hr
  simp [determinantNorm]

theorem drop_bot {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [volume_of_empty_frame ν _ (finrank_bot Ω V), volume_of_empty_frame ν' _ (finrank_bot Ω V), sub_self]

theorem volume_image_add_le (hN : NormScalingInvarianceAll) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : HasOrthogonalBasis b ν W) (hW' : HasOrthogonalBasis b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    size2 (determinantNorm Ω (quotientNorm2 ν f W) (base_proof (W.map f))) + finrank Ω (W.map f) * size2 φ ≤
      size2 (determinantNorm Ω ν' (base_proof (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).quotient2 ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ quotientNorm2 ν f W y := by
    intro y hy
    obtain ⟨v, hWitness, rfl, hvAux⟩ := hex y hy
    rw [← hvAux, inv_mul_le_iff₀ hφ]
    exact hle v hWitness
  have h := (hN Ω V' V' b).comparison10 (quotientNorm2 ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [drop_bot, finrank_bot, neg_log_inv] at h
  simp only [drop] at h
  push_cast at h
  linarith

end VolumeDrop

open VolumeDrop in
theorem volume_drop_of_linear_bound : ImageBoundStep := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ hPhiSpec hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, hValueEq⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_eq_span_variable_pow⟩ := linearIndependent_and_span_base (W.map f)
  have hSpan5 : HasGaloisOrthonormalBasis (fun b => quotientNorm2 (ν b) f W) (Submodule.span Ω (Set.range (base_proof (W.map f)))) := by
    rw [homogeneous_eq_span_variable_pow]; exact hμ
  have hSpanProperty : HasGaloisOrthonormalBasis ν' (Submodule.span Ω (Set.range (base_proof (W.map f)))) := by
    rw [homogeneous_eq_span_variable_pow]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => quotientNorm2 (ν b) f W) _ _ hSpan5 hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ hSpanProperty hi).1
  have hLogBound : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => (finrank Ω (W.map f) : ℝ) * size2 (φ b) :=
    IsAdmissiblePlaceFunction.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) hPhiSpec hPhiSpec
  have hsum : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t =>
      size2 (determinantNorm Ω (quotientNorm2 (ν b) f W) (base_proof (W.map f))) + (finrank Ω (W.map f) : ℝ) * size2 (φ b) :=
    IsAdmissiblePlaceFunction.map₂ hML.both (fun x y => x + y) (by simp) h1 hLogBound
  have hmono := hML.linear2.mono hML.both hsum h2 fun b =>
    volume_image_add_le hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have hAdd2 := hML.linear2.add _ _ h1 hLogBound
  have hOff2 := hML.linear2.smul (finrank Ω (W.map f) : ℝ) _ hPhiSpec
  rw [← hValueEq]
  unfold avgLogCovolume
  have e1 : (mean2 fun b : NormalizedPlace L t =>
      size2 (determinantNorm Ω (quotientNorm2 (ν b) f W) (base_proof (W.map f))) + (finrank Ω (W.map f) : ℝ) * size2 (φ b)) =
      mean2 (fun b : NormalizedPlace L t => size2 (determinantNorm Ω (quotientNorm2 (ν b) f W) (base_proof (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * mean2 (fun b : NormalizedPlace L t => size2 (φ b)) := by
    rw [← hOff2]
    exact hAdd2
  linarith

end ArithmeticCore.ValuedFunctionFields
