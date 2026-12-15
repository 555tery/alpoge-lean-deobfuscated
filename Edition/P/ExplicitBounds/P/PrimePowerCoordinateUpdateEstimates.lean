/- Reading edition
Shows that a unit coordinate update preserves nondegeneracy and combines prime power laws
with a Gram bound to control distance and norm.
-/

import P.ExplicitBounds.T.TranslatedIntegralSupportFamilies
import P.Auxiliary.M.ModularEquidistributionAndCouplings

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

private theorem nondegenerate_coordinate_update {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {α γ : σ}
    (hNonzero : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    Uniform2 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (ModularEquidistribution.rowOp α γ b c)
    (ModularEquidistribution.rowOp_surjective hNonzero hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [ModularEquidistribution.rowOp]
  · simp [ModularEquidistribution.rowOp, hδ]

def coordinateUpdateEstimates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → SampleDomain → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    PrimePowerCombinationLaws ζ κ κ₁ l → CoordinateUpdateGramBound ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → Uniform2 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (perfectFieldFiltration (K := AlgebraicClosure (ZMod p)) p (fun v => residueProjectivePoint (N v : ZMod p)) u
        (residueProjectivePoint ((s₁ : ZMod p) / s₂))) ≤ b →
    let updatedE := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := norm2 (ζ E a)
    let δ := k * e₀ + b
    let μ := mass2 n κ (fun j => a (α, j)) - mass2 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ pairing2 x (ζ updatedE a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ updatedE a) ≤ δ / k + √(2 * μ / k) ∧
      norm2 x ≤ k * r + δ

theorem coordinate_update_estimates : coordinateUpdateEstimates := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNonzero hk hE hN hs₂ hu hx
  dsimp only
  have hCastNeZero2 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [ClassWordReduction.reduce_prime_pow_int_cast hn] using hN) hunit
    (by rw [ClassWordReduction.reduce_prime_pow_int_cast hn, ClassWordReduction.reduce_prime_pow_int_cast hn,
        div_mul_cancel₀ _ hCastNeZero2])
  simp only [ClassWordReduction.reduce_prime_pow_int_cast hn] at bound
  have hUpdate : ∀ v, Uniform2 fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using nondegenerate_coordinate_update hE hNonzero isUnit_one (N v : ZMod (p ^ n))
  have hReduce := ClassWordReduction.frame_norm_eq_of_nondegenerate hζ (nondegenerate_coordinate_update hE hNonzero hunit
      (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := residueProjectivePoint ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := perfectFieldFiltration (K := AlgebraicClosure (ZMod p)) p (fun v => residueProjectivePoint (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => residueProjectivePoint (N v : ZMod p) :=
    ClassWordReduction.residue_point_injective.comp hN
  have hNormLe5 : norm2 h ≤ k * norm2 (ζ E a) := (dist_and_norm_charPGlued_le W.mass p hinj z z s).2.trans_eq <| by
    simp [z, ClassWordReduction.frame_norm_eq_of_nondegenerate hζ (hUpdate _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have hDistLe : dist x h ≤ k * e₀ + b := by
    linarith [(dist_and_norm_charPGlued_le W.mass p hinj u z s).1,
      dist_triangle x (perfectFieldFiltration (K := AlgebraicClosure (ZMod p)) p (fun v => residueProjectivePoint (N v : ZMod p)) u s) h]
  have hip : k * norm2 (ζ E a) ^ 2 - (mass2 n κ (fun j => a (α, j)) - mass2 n κ (fun j => a (γ, j)) + e)
      ≤ pairing2 h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have hClassWord := ClassWordReduction.gram_and_dist_of_near_multiple hk hNormLe5 hReduce hip hDistLe
  refine ⟨hClassWord.1, hClassWord.2, ?_⟩
  have hx₀ : norm2 x = dist x 0 := rfl
  have hh₀ : norm2 h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end ArithBounds.CoordinateTranslation
