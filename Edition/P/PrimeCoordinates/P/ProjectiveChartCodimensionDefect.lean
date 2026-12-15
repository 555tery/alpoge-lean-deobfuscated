/- Reading edition
Computes codimensions of transformed filtration submodules and expresses their
intersection defect through a quadratic filtration invariant, including the prime-field
projective line case.
-/

module

public import P.PrimeCoordinates.H.HomogeneousJetCoefficientMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev transformedChartSubmodule (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (JetCoeffIndex q) :=
  blockOfSubmodules q (PolynomialAction.transformedFamily g fun j => z.step (R - j))

theorem codim_eq_sum_mass_sub {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : size2 A = ∑ j ∈ Finset.range e, a j) :
    codim2 A = ∑ j ∈ Finset.range e, (M.mass2 - a j) := by
  simp [codim2, h, dim_top]

theorem codim_transformed_chart_submodule {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R :
    ℕ} (hz : IsIntegerStep z R) {q : ℕ}
    (hq : 2 * R ≤ q) : codim2 (transformedChartSubmodule g z R q) = q * linearMomentDeficit z R - quadraticMomentDeficit z R := by
  rw [jet_blocks_value_eq_sum, ← triangular_step_codim_sum_eq hz hq]
  refine Finset.sum_congr rfl fun d _ => codim_eq_sum_mass_sub ?_
  rw [PolynomialAction.transformedFamily, PolynomialTruncation.dim_map_of_comap_bot
      (PolynomialTruncation.comap_bot_of_det_ne_zero (det_symPowMatrix_ne_zero hg _)), rank_sigmaTensor,
    Finset.sum_range fun j => size2 (z.step (R - j))]

variable [Infinite K]

theorem chart_codim_defect_eq_fiber_difference {k : ℕ} (D : Data2 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.degree2 ≤ q) :
    ∑ v, codim2 (transformedChartSubmodule (D.g v) (D.z v) (D.R v) q) - codim2 (⨅ v, transformedChartSubmodule (D.g v)
        (D.z v) (D.R v) q) =
      quadraticMomentDeficit (D.supportFiltration.eval2 s) D.degree2 - ∑ v, quadraticMomentDeficit (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : codim2 (⨅ v, transformedChartSubmodule (D.g v) (D.z v) (D.R v) q) =
      q * linearMomentDeficit (D.supportFiltration.eval2 s) D.degree2 - quadraticMomentDeficit
          (D.supportFiltration.eval2 s) D.degree2 := by
    rw [iInf_jet_blocks, jet_blocks_value_eq_sum, ← triangular_step_codim_sum_eq (D.supportFiltration_eval_boundedBy hs) hq]
    exact Finset.sum_congr rfl fun d _ => codim_eq_sum_mass_sub (D.dim_product_eq_sum_steps hs (d + 1))
  have h₂ : linearMomentDeficit (D.supportFiltration.eval2 s) D.degree2 = ∑ v, linearMomentDeficit (D.z v) (D.R v) := by
    simp only [linearMomentDeficit, D.supportFiltration_degree_eq_sum hs, Data2.degree2, Nat.cast_sum,
        Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => codim_transformed_chart_submodule (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_one_point_zmod : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem prime_field_chart_codim_defect {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, codim2 (transformedChartSubmodule (chartMatrix (embed2 p t)) (y t) R q) - codim2 (⨅ t,
        transformedChartSubmodule (chartMatrix (embed2 p t)) (y t) R q) =
      quadraticMomentDeficit (truncatedSupportFiber (primeFieldProjectivePoints p K)
          (extendProjectiveFamily p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, quadraticMomentDeficit (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (primeFieldProjectivePoints p K).card :=
    (Equiv.ofBijective (fun t => (⟨embed2 p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : primeFieldProjectivePoints p K))
      ⟨fun _ _ h => (embed2 p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (primeFieldProjectivePoints p K).equivFin
  let D := chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R
  have he : ∀ t, ((primeFieldProjectivePoints p K).equivFin.symm (e t)).1 = embed2 p t := fun t =>
    congrArg Subtype.val ((primeFieldProjectivePoints p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = chartMatrix (embed2 p t) := fun t => congrArg chartMatrix (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, chartSupportData, extendProjectiveFamily, he, Function.leftInverse_invFun (embed2 p).injective t, (hy t).normalizeTrunc]
  have hR : D.degree2 = (p + 1) * R := by
    rw [Data2.degree2, ← e.sum_comp, ← card_one_point_zmod]
    simp [D, chartSupportData]
  have h := chart_codim_defect_eq_fiber_difference D (pointToModel_ne_zero OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
