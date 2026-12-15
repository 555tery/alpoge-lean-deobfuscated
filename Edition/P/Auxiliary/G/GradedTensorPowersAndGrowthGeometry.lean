/- Reading edition
Establishes nonvanishing and valuation bounds for graded tensor powers and proves
finiteness, convex containment, and half-support bounds for growth configurations.
-/

module

public import P.Auxiliary.G.GradedTensorPowerGrowthWitness

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedTensorGrowth
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem tensorPow_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.scale2 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem tensor_ne_zero {S : StructuralData B Z W V X} {T : StructuralData B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.tensor2 T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem exists_binary_nonzero_specialization {T : StructuralData B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.weightedContraction u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [StructuralData.weightedContraction, Fintype.prod_boole, ← funext_iff] using congrFun h x

def splitPowerCoordinates (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → sumFamily X (fun _ : A => Z × W) p) →
    sumFamily (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem tensor_pow_node_expansion (T : StructuralData B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n →
    sumFamily X (fun _ : A => Z × W) p) :
    scale2 n (T.exposeGrades node) x = (T.scale2 n).exposeGrades node fun p => splitPowerCoordinates X Z W A n p (x p) := by
  classical
  simp only [scale2, StructuralData.exposeGrades]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem mul_val_le_power_node_val (F : Flat) (T : StructuralData B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → EuclideanPlane) :
    n * F.val (mkLabeled (T.exposeGrades node) y) ≤ F.val (mkLabeled ((T.scale2 n).exposeGrades node) y) :=
  F.pow (T.exposeGrades node) y n ▸ F.upper_companion (RatRestricts.sub' (splitPowerCoordinates X Z W A n)
      (tensor_pow_node_expansion T node n)) y

section ErrorParameters
variable {D : PlanarGrowthData B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem node_positions_finite (D : PlanarGrowthData B) (b : B) : (D.nodePoints b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem deformed_positions_finite (D : PlanarGrowthData B) (t : D.J → ℝ) (b : B) : (D.interpolatedPoints t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem node_positions_nonempty (hD : D.Good ε γ₀) (b : B) : (D.nodePoints b).Nonempty :=
  let ⟨a, ha⟩ := hD.jet_block_map_eq_top b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem deformed_positions_nonempty (hD : D.Good ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.interpolatedPoints t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.jet_block_map_eq_top b
  rcases hc : D.indexOf a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.hGammaLower i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.hNodeOfIndex _ _ (hD.hIndexOfEdge j)).trans <| (mem_filter.1 hj).2 ▸ (hD.hNodeOfIndex a i hc).symm.trans ha

omit [Fintype B] in
theorem deformed_positions_subset_hull (hD : D.Good ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.interpolatedPoints t b ⊆ convexHull ℝ (D.nodePoints b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.selectedPoint j) ∈ D.nodePoints (D.segmentNode j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.segment_endpoint_mem_region j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem admissible_hulls_of_finite_subsets {R : Set EuclideanPlane} {K S : B → Set EuclideanPlane} (hK :
    IsConvexBodyFamily R K) (hfin : ∀ b, (S b).Finite)
    (hNonzero : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    IsConvexBodyFamily R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(hNonzero b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem extended_half_support_le (hD : D.Good ε γ₀) {y : V → EuclideanPlane} (hR : ∀ b, D.nodePoints b ⊆ labelHull y) :
    Flat.halfSupportIntegral (D.extendedPositions y) ≤ Flat.halfSupportIntegral y := by
  refine halfSupport_mono_hull _ _ ?_
  rintro (v | a | j | j)
  · exact (labelInHull y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.selectedPoint j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.segment_endpoint_mem_region j)

end ErrorParameters

end AuxiliaryTheory.PlanarValuation.GradedTensorGrowth
