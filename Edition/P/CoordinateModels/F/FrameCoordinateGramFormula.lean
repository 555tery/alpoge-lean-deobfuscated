/- Reading edition
Defines coordinate weights indexed by levels and computes their frame Gram pairing as κ
times the smaller level for matching coordinates and zero otherwise.
-/

module

public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ :
    EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → SampleDomain → ZMod (p ^ n)}

def levelWeight2 (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem levelWeight_zero (α : τ) : levelWeight2 n α 0 = 0 := funext fun q => by simp [levelWeight2]

omit [Fintype τ] in
theorem levelWeight_succ (α : τ) (i : Fin n) : levelWeight2 n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [levelWeight2, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws ζ κ κ₁ l) (hE : Uniform2 fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem zeta_finset_sum {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = coneSum s fun k => ζ E (a k) := by
  rw [coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact zeta_zero h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem zeta_levelWeight_succ (α : τ) (i : Fin n) : ζ E (levelWeight2 n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (levelWeight2 n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change levelWeight2 n α (i + 1) (α, q.2) = _
  simp [levelWeight2, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem gram_zeta_add_right (a b c : τ × Fin n → ℝ≥0) : pairing2 (ζ E a) (ζ E (b + c)) = pairing2 (ζ E a)
    (ζ E b) + pairing2 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem gram_zeta_levelWeight (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    pairing2 (ζ E (levelWeight2 n α i)) (ζ E (levelWeight2 n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [levelWeight_zero, zeta_zero h hE]
  rcases k with _ | k
  · simp [levelWeight_zero, zeta_zero h hE]
  rw [levelWeight_succ α ⟨i, hi⟩, levelWeight_succ γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [EffectiveMixedShimuraModelForm.blockMinGram, min_add_add_right]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
