/- Reading edition
Transports place-indexed slot choices and exponent data to Fin d along an injective
numbering, proves evaluation and bound lemmas, and defines the integer point at which
auxiliary polynomials are evaluated.
-/

import P.ExplicitBounds.P.PresentationCoefficientHouseBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open _root_.NumberField MvPolynomial WeightBudget

section Field
variable {F : Type} [Field F] [NumberField F]

def liftedSlotIndex {d q : ℕ} (num : InfinitePlace F → Fin d) (matrixIndex2 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  matrixIndex2 (Function.invFun num ρ)

open Classical in
def liftedExponents {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem lifted_slot_index_apply {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (matrixIndex2 : InfinitePlace F → Fin q) (w : InfinitePlace F) : liftedSlotIndex num matrixIndex2 (num w) = matrixIndex2 w := by
  unfold liftedSlotIndex
  rw [Function.leftInverse_invFun hnum w]

theorem lifted_exponents_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : liftedExponents num c (num
        w) i = c w i := by
  unfold liftedExponents
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem lifted_exponents_of_not_mem_range {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : liftedExponents num c ρ i = 0 := by
  unfold liftedExponents
  rw [if_neg hρ]

theorem lifted_exponents_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hcLower5 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ liftedExponents num c ρ i ∧ liftedExponents num c ρ i ≤ 1 := by
  unfold liftedExponents
  split_ifs
  · exact ⟨hcLower5 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def auxiliaryAssignment {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (upperUnit : MatrixMultiIndex N q (importedKappa5 N t) → 𝓞 F)
    (y' : MatrixMultiIndex N q (importedKappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : MatrixMultiIndex N q (importedKappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : MultiIndexPresentationVariable N q d (importedKappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (matrixIndex ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => upperUnit g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ, (∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g,
        upperUnit g ^ multiIndexProductExponent N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_minor_poly_eq_residue_sum {N q d r₁ : ℕ} (z : MultiIndexPresentationVariable N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (signedMaximalMinor3 (𝓞 F) j) = signedMaximalMinor (fun b i => z (MultiIndexPresentationVariable.y b i)) j := by
  unfold signedMaximalMinor3 signedMaximalMinor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end ArithBounds.SubspaceTheorem2
