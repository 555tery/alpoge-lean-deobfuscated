/- Reading edition
Combines the complementary height inequality with place restriction and weighted fiber
summation to bound global logarithmic contributions after field extension.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module
open StatementData (ht)

namespace GlobalSumFromComplementaryHeight

theorem log_min_support_finite {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0) (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem weighted_pullback_support_finite {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (hNormConst3 : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v) (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := hNormConst3 v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end GlobalSumFromComplementaryHeight

open GlobalSumFromComplementaryHeight in
theorem global_minor_sum_bound : GlobalSumFromComplementaryHeight := by
  intro hSetup hCS hTransferInput k F L _ _ _ _ _ _ _ _ s x₀ ψ transferCost S B below m h0 h1 hS hB _ hNormConst3
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => transferCost P + Real.log (min (P x₀) (P (1 - x₀))) with hDecompSum
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with hHDef2
  have hCostSupportFinite : (Function.support transferCost).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have hGSupportFinite : (Function.support g).Finite :=
    (hCostSupportFinite.union (log_min_support_finite h0 h1)).subset (Function.support_add _ _)
  have hCostFinsumEq : ∑ᶠ P, transferCost P = ∑ P ∈ S, transferCost P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have hGFinsumLe : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [hDecompSum, finsum_add_distrib hCostSupportFinite (log_min_support_finite h0 h1), hCostFinsumEq]
    linarith
  have hcusp := hTransferInput F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (hNormConst3 a) hGSupportFinite
    have hinf := (hSetup F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => weighted_pullback_support_finite (below a) (m a) g
      (fun v => (hNormConst3 a v).imp fun t ht => ht.1) hGSupportFinite
  have hInfinitePlaceSumEq : ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hHDef2, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (transferCost (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, hInfinitePlaceSumEq, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) := Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end ArithmeticCore.UniformExplicitBoundsForm
