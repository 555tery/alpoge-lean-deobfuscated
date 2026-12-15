/- Reading edition
Collects small lemmas on singleton embeddings, Gram form scaling, unit nondegeneracy, zero
and single-coordinate tagged elements, and truncation distance bounds controlled by norm
squared over A.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws

@[expose] public section

open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
open MetricCone

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem only_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem gram_scale (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    blockMinGram σ n κ x y = blockMinGram σ n 1 x y * κ := by
  simp only [blockMinGram]
  split_ifs <;> simp

theorem nondegenerate_unit {Γ : Type} [Fintype Γ] {E : Unit → SampleDomain → Γ} (h : Uniform2 fun ω α => E α ω) : Uniform2 (E ()) :=
  (PrimeCoordinates.nondegenerate_family_iff.1 h).1 ()

theorem dist_truncate_le {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) (A : ℝ≥0) :
    dist x (x.truncate2 A) ≤ 2 * dist x y + dist y (y.truncate2 A) := by
  have short := (Filtration2.lipschitz_truncate A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.truncate2 A) (x.truncate2 A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ :
    PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
  (hE : Uniform2 fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, MetricCone.zero_smul']

theorem zeta_single (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_truncate_zeta_le (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : MetricCone.norm2 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).truncate2 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have hPow4 := pow_le_pow_left₀ (MetricCone.normOf_nonneg _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).truncate2 (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
