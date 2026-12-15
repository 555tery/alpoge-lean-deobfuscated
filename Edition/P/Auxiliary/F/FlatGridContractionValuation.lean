/- Reading edition
Represents grid contraction through a local kernel and bounds its flat valuation by the
sum of the individual grid tensor valuations.
-/

module

public import P.Auxiliary.W.WeightedGridContractions
import P.Auxiliary.L.LocalKernelsAndTensorValuations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PrefixMass
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlane)

private theorem position_eq_sum_succ_smul (q : V → Fin m) (v : V) :
    gridLabel y (gridEmbedding q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((gridEmbedding q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold gridEmbedding
    split_ifs <;> simp [add_smul]
  simp [gridLabel, h, sum_add_distrib]

private def gridTensorProduct (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem val_gridTensorProduct_le (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (mkLabeled (gridTensorProduct G) (gridLabel y)) ≤ ∑ t, F.val (mkLabeled (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.upper_companion (T := bigTensor B) (RatRestricts.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.bigTensor B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.val_le_of_factorization (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.val_translate (mkLabeled (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (mkLabeled (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : GridBoundary V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : GridBoundary V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (gridEmbedding q v, v) = r q a v then 1 else 0

private theorem grid_kernel_local : GradedValuationTheory.Loc (fun s : GridBoundary V m =>
    gridLabel y s.1) (gridLabel y) (kernel r θ) := by
  classical
  unfold kernel
  refine GradedValuationTheory.Loc.mul (GradedValuationTheory.Loc.abelianProd _ fun s _ =>
      GradedValuationTheory.DependsOnlyOnLabel.compare_of_coordinate_dependence (p :=
      gridLabel y s.1) fun x x' w w' hx hw => ?_)
    (GradedValuationTheory.Loc.abelianProd _ fun q _ =>
        GradedValuationTheory.DependsOnlyOnLabel.compare_of_coordinate_dependence (p := ∑ u, (((q u : ℕ) :
        ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (gridEmbedding q v, v) (position_eq_sum_succ_smul y q v)]

private theorem eq_gridAssignment_iff (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => gridAssignment r z x s.1 s.2) ↔
      (∀ s : GridBoundary V m, w s.1 = x s) ∧ ∀ q v, w (gridEmbedding q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨gridAssignment_boundary r z x, gridAssignment_embedding r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, gridEmbedding q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, gridAssignment_embedding]
    · exact (h1 ⟨(t, v), ht⟩).trans (gridAssignment_boundary r z x ⟨(t, v), ht⟩).symm

private theorem gridContraction_eq_kernel_apply (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    gridContraction r θ G = GradedValuationTheory.applyKernel (kernel r θ) (gridTensorProduct G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => gridAssignment r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [eq_gridAssignment_iff, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [GradedValuationTheory.applyKernel, hK, sum_mul]
  rw [sum_comm]
  simp [gridContraction, gridTensorProduct]

theorem val_gridContraction_le_sum (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : gridContraction r θ G ≠ 0) :
    F.val (mkLabeled (gridContraction r θ G) fun s => gridLabel y s.1) ≤ ∑ t, F.val (mkLabeled (G t) y) := by
  refine le_trans ?_ (val_gridTensorProduct_le y F G (factor_ne_zero_of_contraction_ne_zero r θ h))
  rw [gridContraction_eq_kernel_apply]
  exact GradedValuationTheory.val_applyKernel_le F.toTensorValuation (grid_kernel_local r θ y) _

end AuxiliaryTheory.PlanarValuation.PrefixMass
