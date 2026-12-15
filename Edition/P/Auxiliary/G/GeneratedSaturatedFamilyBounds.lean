/- Reading edition
Studies saturated families generated from 2×2 matrix data, proving boundary values and
monotonicity, membership of polynomial actions in products, and dimension bounds via
generic fibers of step intersections.
-/

module

public import P.Auxiliary.S.SupportFiltrationConstruction
import P.Auxiliary.E.EvaluationBoundsForGradedFamilies
public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace PairingEstimates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : Data2 M k)

theorem stepIndex_totalRadius_sub (j : ℕ) : D.stepIndex (D.degree2 - j) = j + 1 := by
  rw [Data2.stepIndex, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem firstRow_ne_zero (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem polynomialAction_mem_product (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    PolynomialAction.mul_vec_eq_of_cm_fixed_torsion (1 + ∑ v, j v) (∏ v, linearForm (D.g v) 0 ^ j v) w ∈
        (D.product_le_sections (1 + ∑ v, j v)).1 := by
  refine FiniteRankModel.mem_iInf_of_finite.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine PolynomialAction.linear_form_pow_mul_mem (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (PolynomialAction.degree_lt_of_natDegree_lt ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => PolynomialAction.natDegree_linear_form_pow_le (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem exists_eval_ne_zero : ∃ p, D.IsAdapted p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => GradedSaturation.eventually_linearForm_ne_zero (firstRow_ne_zero D v)).exists
  exact ⟨point2 s, pointToModel_ne_zero s, hs⟩

theorem generatedFamily_zero : D.generatedFamily 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e =>
    (D.saturatedFamily_zero_eq_bot e).trans (SaturatedFamily.const_bot_apply e).symm)
theorem generatedFamily_eq_top_of_large {e : ℕ} (he : 2 * D.degree2 < e) : D.generatedFamily e = SaturatedFamily.const ⊤ :=
  SaturatedFamily.ext (funext fun e' => (D.saturatedFamily_eq_top_of_large he e').trans (SaturatedFamily.const_top_apply e').symm)
theorem generatedFamily_mono {e e' : ℕ} (h : e ≤ e') : D.generatedFamily e ≤ D.generatedFamily e' := D.saturatedFamily_monotone h

theorem dim_inf_succ_le (𝔟 : SaturatedFamily M) (e : ℕ) : FiniteRankModel.size2 (M := M) (𝔟.b (e + 1) ⊓ D.product_le_sections (e + 1)) ≤
    FiniteRankModel.size2 (M := M) (𝔟.b e ⊓ D.product_le_sections e) + (𝔟.inf2 (D.generatedFamily (e + 1))).growthRate := by
  obtain ⟨s, hs⟩ := exists_eval_ne_zero D
  have hs' : D.IsAdapted (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data2.ratio_scalar_descends] at h ⊢
    linear_combination -h)⟩
  rw [GradedSaturation.dim_eq_eval_add_comap_shift hs.1, SubmoduleModel.Sub.comap_inf2,
      𝔟.sat _ _ e (GradedSaturation.perp_pair_ne_zero hs.1), D.sections_comap_linear hs', add_comm,
    ← SaturatedFamily.dim_eval_eq_growthRate _ hs.1]
  refine add_le_add le_rfl (FiniteRankModel.dim_strictMono.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (SubmoduleModel.Sub.map_mono2 _ ?_)))
  exact inf_le_inf_left _ (D.sections_le_saturatedFamily le_rfl)

theorem dim_inf_le_sum_genericFiber (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FiniteRankModel.size2 (M :=
    M) (𝔟.b e ⊓ D.product_le_sections e) ≤
    ∑ j ∈ Finset.range e, FiniteRankModel.size2 (M := M) (𝔟.eval2 p ⊓ (D.generatedFamily (j + 1)).eval2 p) := by
  induction e with
  | zero => simp [GradedSaturation.dim_fin_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (dim_inf_succ_le D 𝔟 e).trans (add_le_add ih (SaturatedFamily.scaled_inter_rank_le_val_inf _ _ hp))

theorem iInf_step_le_genericFiber (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.generatedFamily (1 + ∑ v, j v)).eval2 p := by
  intro x hx
  have sat := PolynomialTruncation.ExactPolynomialComap.abelianProd (a := D.product_le_saturatedFamily (1 + ∑ v,
      j v)) Finset.univ fun v =>
    (PolynomialTruncation.ExactPolynomialComap.ratio_scalar_descends (D.saturatedFamily_isSaturated _) (firstRow_ne_zero D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.product_le_saturatedFamily (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, SubmoduleModel.Sub.mem_comap2]
    convert D.sections_le_saturatedFamily le_rfl (polynomialAction_mem_product D j (w :=
        x ()) (FiniteRankModel.mem_iInf_of_finite.1 hx)) using 1
    funext r
    simp [arithmeticAction_apply, multMatrix, PolynomialAction.mul_vec_eq_of_cm_fixed_torsion, linearForm]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.generatedFamily (1 + ∑ v, j v)).b e).map (evalRow p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [arithmeticAction_apply, evalRow]

theorem iInf_step_le_supportFiltration (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤
    (D.supportFiltration.eval2 p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have hSubEqCeil : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.degree2 - (∑ v, j v : ℕ) := by
      rw [Data2.degree2, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => hSubEqCeil v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.supportFiltration.eval2 p).anti le)
    change _ ≤ (D.generatedFamily (D.stepIndex _)).eval2 p
    rw [stepIndex_totalRadius_sub, add_comm]
    exact (iInf_mono fun v => by rw [hSubEqCeil, ← (D.int v).1]).trans (iInf_step_le_genericFiber D j p)
  · obtain ⟨v, hCeilNotLe⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hCeilNotLe)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end PairingEstimates
end LocalModels
end AuxiliaryTheory
