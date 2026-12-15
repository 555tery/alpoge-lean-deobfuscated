/- Reading edition
Establishes a frame restriction law using preservation of nondegeneracy under coordinate
embeddings, independence of selected residue rows, and uniqueness under controlled
approximation.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace RowRestrictionOfTransport

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_forall_controlled_approx2 {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} (h : ∀ ε > 0,
    ControlledApprox x y ε) : x = y := by
  have le : ∀ {x y : Filtration2 L}, (∀ ε > 0, ControlledApprox x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact Filtration2.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem nondegenerate_comp_embedding {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q :
    ℕ} [NeZero q] {E : σ → SampleDomain → ZMod q}
    (hE : Uniform2 fun ω α => E α ω) (i : τ ↪ σ) : Uniform2 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem is_frame_of_coeff_zero_eq_selection {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M :
    Matrix τ σ (ResidueClosureWittVectors p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame2 M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame2
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end RowRestrictionOfTransport

open RowRestrictionOfTransport in
theorem row_restriction_of_transport : RowRestrictionOfTransport := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZ hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let instFintypeT : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (ResidueClosureWittVectors p) := fun b => match b with
    | false => (1 : Matrix σ σ (ResidueClosureWittVectors p))
    | true => S.map (Int.cast : ℤ → ResidueClosureWittVectors p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have hCastFrame : IsFrame2 (S.map (Int.cast : ℤ → ResidueClosureWittVectors p)) := is_frame_of_coeff_zero_eq_selection i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have hOneFrame : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame2 (1 : Matrix ρ ρ (ResidueClosureWittVectors p)) := fun {ρ} _ _ =>
    is_frame_of_coeff_zero_eq_selection (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, hESpec⟩ := tr Z w L b hZ hw fun b => by cases b; exacts [hOneFrame, hCastFrame]
  have hNondegSubfamily : Uniform2 fun ω k => E (i k) ω := nondegenerate_comp_embedding hE i
  have hSumEqSubfamily : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : Uniform2 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hNondegSubfamily using 3 with ω k
    exact congrFun (congrFun hSumEqSubfamily k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (ResidueClosureWittVectors p)) a' hE hU hOneFrame
  rw [hSumEqSubfamily, rule.base _ a' hNondegSubfamily, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → ResidueClosureWittVectors p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine eq_of_forall_controlled_approx2 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := hESpec (ε / 2) (half_pos hε)
  have h0 : ControlledApprox (mapFilt hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : ControlledApprox (mapFilt hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → ResidueClosureWittVectors p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
