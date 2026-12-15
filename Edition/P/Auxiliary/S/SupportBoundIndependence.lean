/- Reading edition
Shows that increasing one support bound transforms the corresponding subobject by a matrix
map, then proves that changing valid bounds preserves filtration steps and evaluations.
-/

module

public import P.Auxiliary.S.SupportFiltrationConstruction
public import P.Auxiliary.S.SymmetricPowerChartIndependence
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundIndependence
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k k' : ℕ}

def component2 (D : Data2 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotone_shifted_step (D : Data2 M k) (v : Fin k) : Monotone (component2 D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem mem_iff_forall_shifted_step {D : Data2 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.product_le_sections e).1 ↔ ∀ v, x ∈ (filteredWindow (D.g v) (component2 D v) e).1 := FiniteRankModel.mem_iInf_of_finite

def withBounds (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStep (D.z v) (R v)) : Data2 M k := { D with R := R, int := h }

theorem ext_of_fields_eq {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem exists_common_bounds {N : FiniteRankModel.{0} K} (D : Data2 M k) (D' : Data2 N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsIntegerStep (D.z v) (R v)) ∧ ∀ v, IsIntegerStep (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem sub_eq_map_of_bound_succ {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (hWitness : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.product_le_sections (e + 1) = (D.product_le_sections e).map (shiftMatrix (D.g v 0 0) (D.g v 0 1) e) := by
  have node : filteredWindow (D'.g v) (component2 D' v) (e + 1) =
      (filteredWindow (D.g v) (component2 D v) e).map (shiftMatrix (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine symPowFamily_cons_bot ?_ (fun j => ?_) e
    · simpa [component2, hz, hWitness] using (D.int v).2.2
    · simp [component2, hz, hWitness]
  have other : ∀ w ≠ v, (filteredWindow (D'.g w) (component2 D' w) (e + 1)).comap2 (shiftMatrix (D.g v 0 0) (D.g v 0 1) e) =
      filteredWindow (D.g w) (component2 D w) e := fun w h => by
    have : component2 D' w = component2 D w := funext fun j => by rw [component2, component2, hz, hw w h]
    rw [hg, this, comap_symPowFamily_shiftMatrix (D.det w) (D.pairwise_first_rows_independent h) (monotone_shifted_step D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (mem_iff_forall_shifted_step.1 hx v)
    refine ⟨y, mem_iff_forall_shifted_step.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (mem_iff_forall_shifted_step.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine mem_iff_forall_shifted_step.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, mem_iff_forall_shifted_step.1 hy w, rfl⟩, (other w h).ge (mem_iff_forall_shifted_step.1 hy w)]

variable [Infinite K]

theorem generated_le_iff_sub_le {D : Data2 M k} {e : ℕ} {𝔟 : SaturatedFamily M} : D.generatedFamily e ≤ 𝔟 ↔
    D.product_le_sections e ≤ 𝔟.b e :=
  ⟨fun h => (D.sections_le_saturatedFamily le_rfl).trans (h e), D.generatedFamily_le_of_sections_le⟩

theorem generated_eq_of_sub_eq {D : Data2 M k} {D' : Data2 M k'} {e : ℕ} (h : D'.product_le_sections e =
    D.product_le_sections e) : D'.generatedFamily e = D.generatedFamily e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [generated_le_iff_sub_le, generated_le_iff_sub_le, h]

private theorem step_eq_of_bound_succ {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (hWitness : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.degree2 = D.degree2 + 1) (a : ℝ) :
    D'.supportFiltration.step a = D.supportFiltration.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.generatedFamily (D'.stepIndex a) = D.generatedFamily (D.stepIndex a)
  obtain h | ⟨h, h'⟩ : D'.stepIndex a = D.stepIndex a + 1 ∨ D'.stepIndex a = 0 ∧ D.stepIndex a = 0 := by
    simp only [Data2.stepIndex, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, generated_le_iff_sub_le, generated_le_iff_sub_le, sub_eq_map_of_bound_succ hg hz hWitness hw,
        map_le_iff_le_comap2, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact generated_eq_of_sub_eq (Sub.eq_of_isEmpty _ _)

private theorem step_eq_of_bounds_le {D' : Data2 M k} (a : ℝ) (n : ℕ) : ∀ D : Data2 M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.degree2 = D.degree2 + n → D'.supportFiltration.step a = D.supportFiltration.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [ext_of_fields_eq hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, hWitness⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := withBounds D _ fun w => (D.int w).mono (up w)
    have sum : D₁.degree2 = D.degree2 + 1 := by simp [D₁, withBounds, Data2.degree2, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (step_eq_of_bound_succ (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, withBounds]) (fun w h => by simp [D₁, withBounds, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, withBounds] using hWitness
    · simpa [D₁, withBounds, h] using le w

theorem step_with_bounds (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStep (D.z v) (R v)) (a : ℝ) :
    (withBounds D R h).supportFiltration.step a = D.supportFiltration.step a := by
  have up : ∀ {D D' : Data2 M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.supportFiltration.step a = D.supportFiltration.step a :=
    fun hg hz le => step_eq_of_bounds_le a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, IsIntegerStep (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := withBounds D _ int) (D := withBounds D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem eval_with_bounds (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStep (D.z v) (R v)) (p : K × K) :
    (withBounds D R h).supportFiltration.eval2 p = D.supportFiltration.eval2 p :=
  Filtration2.ext (funext fun a => congrArg (SaturatedFamily.eval2 · p) (step_with_bounds D R h a))

end BoundIndependence
end LocalModels
end AuxiliaryTheory
