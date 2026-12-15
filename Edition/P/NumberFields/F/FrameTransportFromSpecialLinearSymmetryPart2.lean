/- Reading edition
Uses a padded coordinate selection matrix that preserves frames to derive frame transport
from label symmetry for matrices of determinant one.
-/

import P.NumberFields.W.WittLabelSymmetryAndFrameTransportPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)
open AuxiliaryTheory.PrimeCoordinates (Uniform2 uniform_fibers_surjective_add_hom)

namespace FrameTransportOfDetOneSymmetry

def paddedSelectionMatrix {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem padded_selection_apply {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((paddedSelectionMatrix i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [paddedSelectionMatrix]

theorem mul_padded_selection_at_image {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (paddedSelectionMatrix i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [paddedSelectionMatrix]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [paddedSelectionMatrix, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_mul_padded_selection {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (ResidueClosureWittVectors p)} (hM : IsFrame2 M) : IsFrame2 (M * (paddedSelectionMatrix i).map
        (Int.cast : ℤ → ResidueClosureWittVectors p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure p)
      (PrimeCoordinates.PrimeFieldClosure p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (paddedSelectionMatrix i).map (Int.cast : ℤ → ResidueClosureWittVectors p)) γ l).coeff 0) =
          fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, mul_padded_selection_at_image]
  rw [h]
  exact hM

theorem isFrame_mul_of_isUnit_det {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (ResidueClosureWittVectors p)} {w :
    Matrix σ A (ResidueClosureWittVectors p)}
    (hL : IsFrame2 L) (hw : IsFrame2 w) : IsFrame2 (L * w) := by
  let f : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end FrameTransportOfDetOneSymmetry

open FrameTransportOfDetOneSymmetry in
theorem transport_of_det_one_label_symmetry : FrameTransportOfDetOneSymmetry := by
  intro hMatrixWitness p _ _ W n ζ ξ κ _ _ _ rule hMove A σ I τ _ _ _ _ _ _ Z w L a hZSpec hw hL
  classical
  obtain ⟨i, g, hEmbeddingSpec, hg⟩ := hMatrixWitness p A σ w hw
  obtain ⟨V, hComapTop, -, -⟩ := rule.remove_basic_tensor (B := Unit) Z Z hZSpec hZSpec
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (ResidueClosureWittVectors p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (ResidueClosureWittVectors p) := (paddedSelectionMatrix i).map (Int.cast : ℤ → ResidueClosureWittVectors p)
  let Q : Matrix A (A ⊕ Unit) (ResidueClosureWittVectors p) := (paddedSelectionMatrix (Function.Embedding.refl A)).map
      (Int.cast : ℤ → ResidueClosureWittVectors p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hEmbeddingSpec]
  have hMatrixProductEq : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, mul_padded_selection_at_image]
      simp [g', e, P, Matrix.mul_apply, paddedSelectionMatrix, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, paddedSelectionMatrix, (hg α).1]
  obtain ⟨-, hMoveWitness⟩ := hMove g' hdet'
  obtain ⟨E, hE, hESpec⟩ := hMoveWitness (Sum.elim Z V) (fun j => L j * P) a hComapTop fun j => isFrame_mul_padded_selection i (hL j)
  have hsub : Uniform2 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := hESpec ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hSumEqSelectedRows : (fun α ω => ∑ β, ((paddedSelectionMatrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact padded_selection_apply i (fun β => E β ω) α
  have hSumEqSelectedEntries : (fun ω α => ∑ β, ((paddedSelectionMatrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) =
      fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact padded_selection_apply i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((paddedSelectionMatrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact padded_selection_apply (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hSumRefl : (fun ω l => ∑ β, ((paddedSelectionMatrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact padded_selection_apply (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (paddedSelectionMatrix i) (L j) (a j) hE (by rw [hSumEqSelectedEntries]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (paddedSelectionMatrix (Function.Embedding.refl A)) (L j * w) (a j) hComapTop
    (by rw [hSumRefl]; exact hZSpec) (isFrame_mul_of_isUnit_det (hL j) hw)
  rw [hSumEqSelectedRows] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← hMatrixProductEq, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
