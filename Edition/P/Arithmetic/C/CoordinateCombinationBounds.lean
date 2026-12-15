/- Reading edition
Shows that replacing one coordinate family by a unit multiple plus a multiple of a
distinct family preserves nondegeneracy, then uses this to establish the weighted curve
height bound for coordinate combinations.
-/

import P.Arithmetic.W.WindowWeightComparisonEstimates
import P.Auxiliary.M.ModularEquidistributionAndCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.CoordinateCombination
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution
  ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem nondegenerate_update_unimodular {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {α γ : σ} (hNonzero : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    Uniform2 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (uniform_fibers_surjective_add_hom (rowOp α γ b c) (rowOp_surjective hNonzero hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [rowOp]
  · simp [rowOp, hδ]

theorem coordinate_combination_bounds : PrimePowerCombinationApproximation := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNonzero hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [reduce_prime_pow_int_cast hn] using hN) isUnit
    (by rw [reduce_prime_pow_int_cast hn, reduce_prime_pow_int_cast hn, div_mul_cancel₀ _ hp])
  simp only [reduce_prime_pow_int_cast hn] at bound
  have hinj : Function.Injective fun v => residueProjectivePoint (((N v : ℤ) : ZMod p)) := residue_point_injective.comp hN
  have hUpdate : ∀ v, Uniform2 fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using nondegenerate_update_unimodular hE hNonzero isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := nondegenerate_update_unimodular hE hNonzero isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hBound := frame_norm_eq_of_nondegenerate hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := residueProjectivePoint (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := perfectFieldFiltration (K := AlgebraicClosure (ZMod p)) p (fun v => residueProjectivePoint (((N v : ℤ) : ZMod p))) z s with hh
  have hDistPair := dist_and_norm_charPGlued_le W.mass p hinj u z s
  have hDistSelf := dist_and_norm_charPGlued_le W.mass p hinj z z s
  have hNormH : MetricCone.norm2 h ≤ k * MetricCone.norm2 (ζ E a) := hDistSelf.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => frame_norm_eq_of_nondegenerate hζ (hUpdate v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have controlled_approx_of_same_point : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (perfectFieldFiltration (K := AlgebraicClosure (ZMod p)) p
        (fun v => residueProjectivePoint (((N v : ℤ) : ZMod p))) u s) h
    linarith [hDistPair.1]
  have pairing2 : k * MetricCone.norm2 (ζ E a) ^ 2 -
      (mass2 n κ (fun j => a (α, j)) - mass2 n κ (fun j => a (γ, j)) + e) ≤
      MetricCone.pairing2 h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have hResult := gram_and_dist_of_near_multiple hk hNormH hBound pairing2 controlled_approx_of_same_point
  refine ⟨hResult.1, hResult.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : MetricCone.norm2 h = dist h 0 := rfl
  linarith

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.CoordinateCombination
