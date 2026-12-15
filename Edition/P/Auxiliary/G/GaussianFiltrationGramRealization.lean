/- Reading edition
Computes Gaussian mixed moments and intersection dimensions of ray cut filtrations to
identify their cone metric Gram entries with the prescribed matrix.
-/

module

public import P.Auxiliary.G.GaussianCutSubmodules
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
public import P.Auxiliary.G.GaussianPairQuadrantMeasures
import P.Auxiliary.C.CoordinateTailFiltration
import P.Auxiliary.M.MeasureTailsAndLatticeSplittings

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiltrationRealization

theorem integral_mul_gaussianPair (p q s : ℝ) : ∫ z, z.1 * z.2 ∂gaussianPair p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [integral_gaussianPair p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : TaggedMatrixRank C R} {ρ : RankRealization r} {c₀ : C} {r₀ : R}

theorem le_ray_cut (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.cut2 k₀ γ c b :=
  (ρ.isGLB_ray_cut k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem cutOutInWeight_le (ρ : RankRealization r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.cut2 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_ray_cut k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : IsGaussianRealizable r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_unit_interval_eq_one (ρ : RankRealization r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.one_eq_exp hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.rel_sup_left, ρ.rel_U_K_eq_one, one]

variable (W : IntervalDimensionModel ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem coordinate_mass_eq_one (j : J) : W.N.mass2 = 1 := by
  rw [← FiniteRankModel.lattice_unitDim_eq, CoordinateFiltrations.mass_eq_rel W le_sup_right,
      rel_unit_interval_eq_one h hc hr ρ j, ENNReal.toReal_one]

theorem isFiltration_truncated (j : J) : IsFiltration fun b => W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine MeasureFiltrations.isFiltration_of_measure_tail (fun _ _ hb =>
      (W.read Unit).mono (ρ.ray_cut_mono_height_antitone_slope _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [CoordinateFiltrations.val_read_eq_rel W (le_ray_cut ρ _ _ _ _) (cutOutInWeight_le ρ _ (hc j) _ _),
      h.rel_cut_eq hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [FiniteRankModel.lattice_unitDim_eq, coordinate_mass_eq_one h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem dim_inf_eq_gaussianQuadrant (a b : ℝ) : FiniteRankModel.size2 (M := W.N) (W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b)) = gaussianQuadrant p q s a b := by
  rw [← CoordinateFiltrations.read_inf_eq W (le_ray_cut ρ _ _ _ _) (cutOutInWeight_le ρ _ (hc j) _ _)
      (le_ray_cut ρ _ _ _ _) (cutOutInWeight_le ρ _ (hc j') _ _),
    ← FiniteRankModel.val_eq_dim, CoordinateFiltrations.val_read_eq_rel W (le_inf (le_ray_cut ρ _ _ _ _) (le_ray_cut ρ _ _ _ _))
      (inf_le_left.trans (cutOutInWeight_le ρ _ (hc j) _ _)), h.rel_cut_inf_eq hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem gram_eq_of_ray_cut_steps {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b)) : MetricCone.pairing2 x y = G j j' := by
  have law : Filtration2.jointMeasure x y = gaussianPair p q s := Filtration2.jointMeasure_unique x y fun a b => by
    rw [gaussianPair_quadrant, hx, hy, FiniteRankModel.val_eq_dim, dim_inf_eq_gaussianQuadrant h hc hr W hp hq hs]
  rw [Filtration2.inner_eq_integral_mul, law, integral_mul_gaussianPair, hq]

end AuxiliaryTheory.PlanarValuation.FiltrationRealization
