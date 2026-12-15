/- Reading edition
Constructs a matrix functional on Euclidean tags from logarithmic growth limits by
rescaling nonnegative coordinates by the square roots of their growth rates.
-/

module

public import P.Auxiliary.C.ConfigurationAttachmentRefinements
public import P.Auxiliary.P.PairingProductsAndRowComparison
import P.Auxiliary.G.GaussianLimitOfScaledPairs

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem exists_euclidean_tagged_matrix_limit (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : TaggedMatrixRank (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), IsGaussianRank r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (matrixPair 1 (fun k => (productConfig (n j) j (b k).c).up (-(b k).h))
          (fun i => (productConfig (n j) j (a i).c).up (a i).h) m).ex F 1) hyperUltrafilter
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (hyperUltrafilter : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hGaussianLimit : VanishingRadius (hyperUltrafilter : Filter ℕ) (GaussianLimit.gaussianSequence n e) :=
      fun ξ => (GaussianLimit.gaussianSequence_radius_tendsto n e ξ).mono_left hhy
  have hGaussianPairLimit := fun ξ ζ => (GaussianLimit.tendsto_pair_ex_gaussian F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := exists_eigen_rank_ultralimit F hyperUltrafilter one_pos (GaussianLimit.gaussianSequence n e)
      (GaussianLimit.gaussianSequence n e) hGaussianLimit hGaussianLimit
    fun ξ ζ => ⟨_, (hGaussianPairLimit ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ xiPrime β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.one2 F ξ ζ) (hGaussianPairLimit ξ ζ)⟩,
    fun b a m hb ha => GaussianLimit.tendsto_ex_to_norm F he hn hhy hr b a m hb ha⟩
  · refine GaussianLimit.norm_log_convex F n e hr m hθ (fun _ => GaussianLimit.isConvexCombo_self θ _) ?_
    rintro (_ | i)
    exacts [rfl, GaussianLimit.isConvexCombo_self θ _]
  · refine GaussianLimit.norm_log_convex F n e hr m hθ ?_ fun _ => GaussianLimit.isConvexCombo_self θ _
    rintro (_ | k)
    exacts [rfl, GaussianLimit.isConvexCombo_self θ _]

end AuxiliaryTheory.PlanarValuation
