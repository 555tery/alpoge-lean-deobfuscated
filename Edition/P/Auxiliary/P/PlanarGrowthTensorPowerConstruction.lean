/- Reading edition
Combines interpolation estimates, integer dimension choices, and valuation bounds to
construct a nonzero tensor power contraction satisfying cluster inequalities and an
approximate valuation lower bound.
-/

module

public import P.Auxiliary.U.UniformPenaltyForInterpolatedGrowth
public import P.Auxiliary.G.GrowthModelContractionReduction
public import P.Auxiliary.W.WeightedSegmentDistanceEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowth
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : PlanarGrowthData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}
  (F : Flat) (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.nodePoints b ⊆ R)

def regionGrowthPlacement (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, position_mem_region hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.selectedPoint j), position_mem_region hR _⟩) fun j => ⟨D.position2 j,
        segment_endpoint_mem_region hD hc hR j⟩))

theorem coe_region_growth_placement (y : V → R) : Subtype.val ∘ regionGrowthPlacement hD hc hR y =
    D.extendedPositions (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_fiber_val_le_add_segment_dist (hG : 0 < G) (ψ : GradedValuation (R ⊕ D.J) B G) {F' :
    TensorValuation (R ⊕ D.J)} (hF' : ψ.ExtendsTensorValuation F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.comap2 .inl).I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // growthLabelNode D h = b} => Sum.map (regionGrowthPlacement hD hc hR y) id (growthLabelVertex D h)) +
        ∑ j, F'.d (.inr j) (.inl (regionLabelPosition hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.nodeCost_le_add_sum_dist hG hF' b
    (fun h : {h // growthLabelNode D h = b} => Sum.map (regionGrowthPlacement hD hc hR y) id
        (growthLabelVertex D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (growthLabelNode D) fun h =>
    F'.d (Sum.map (regionGrowthPlacement hD hc hR y) id (growthLabelVertex D h)) (.inl (regionLabelPosition hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.d_self _

include hD in
theorem total_integral_drop_le_weighted_sum (t : D.J → Set.Icc (0 : ℝ) 1) : totalIntegralDrop D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.segmentNode]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {ExtendedLabel Db : Type} {Dc : D.J → Type} [Fintype ExtendedLabel] [Nonempty ExtendedLabel] [Fintype Db] [Nonempty Db]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem exists_growth_model_val_bound (hG : 0 < G) {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (hLamLowerBound : Real.log (Fintype.card ExtendedLabel) = lam) (hM : Real.log (Fintype.card Db) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.segmentLength j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (hUniformBound11 : ∀ j, ρ + lam * (D.segmentLength j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : GradedValuation (R ⊕ D.J) B G) (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val Sum.inl) :
        ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, halfSupportIntegral2 (D.nodePoints b) + M * ∑ j, D.segmentLength j +
        ((ψ.comap2 .inl).val T y + lam * ∑ b, symmetricTowerExcess hD hc hR (ψ.comap2 .inl) t b) - κ *
            totalIntegralDrop D (fun j => t j) -
        ρ * ∑ j, (D.segmentLength j + lam) ≤ ψ.val (extendGradedFamily D ExtendedLabel Db Dc T)
            (Sum.map (regionGrowthPlacement hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_tensorValuation_of_point hG
  have hLamNonneg : 0 ≤ lam := hLamLowerBound ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlane) q := fun p q => by
    have hRestrictEq : F'.comap2 Sum.inl = F.toTensorValuation.comap2 Subtype.val :=
      TensorValuation.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← TensorValuation.comap_d, hRestrictEq, TensorValuation.comap_d, F.distEq]
  have hExistsT : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.segmentLength j + t * ((lam - κ) * D.γ j) - (ρ * D.segmentLength j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (regionLabelPosition hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (regionGrowthPlacement hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (regionGrowthPlacement hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine exists_jointly_surjective_system F' _ _ _ (fun t => .inl (regionLabelPosition hD hc hR (fun _ =>
        t) (.inr j))) (hD.residueCount_pos j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg j)) hρ.le hLamNonneg (hUniformBound11 j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using hExistsT
  refine ⟨t, le_trans ?_ (growth_model_val_lower_bound D ExtendedLabel Db Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_fiber_val_le_add_segment_dist hD hc hR hG ψ hF' y t) hLamNonneg
  have h3 := mul_le_mul_of_nonneg_left (total_integral_drop_le_weighted_sum hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.segmentLength j + t j * ((lam - κ) * D.γ j) - (ρ * D.segmentLength j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (regionLabelPosition hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.segmentLength j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.segmentLength j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (regionLabelPosition hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show regionLabelPosition hD hc hR (fun _ => t j) (.inr j) = regionLabelPosition hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.comap2 .inl).val T y = ψ.val T fun v => Sum.map (regionGrowthPlacement hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [symmetricTowerExcess, totalIntegralDrop, sum_sub_distrib] at h3 ⊢
  rw [hLamLowerBound, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem exists_growth_dimensions (hD : D.Good ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.segmentLength j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.segmentLength j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.segmentLength j := by
  have hLogBound28 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => hLogBound28.eventually_ge_atTop (ρ + lam * (D.segmentLength j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, hmRho⟩ := ((eventually_gt_atTop 0).and (h1.and (eventually_log_nat_approx_shift hρ))).exists
  choose d hd using fun j => hmRho ((lam - κ) * D.γ j / D.segmentLength j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg j)) (hD.residueCount_pos j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section coordinate_product
variable {n : ℕ} (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
  (φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ) (x₀ : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p)

private theorem log_card_fin_fun2 (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_contraction_node_cost : ∑ b, (contractionDataOfTensorPower u θ φ x₀).nodeEntropy b =
    n * (Real.log (Fintype.card ExtendedLabel) * ∑ b, halfSupportIntegral2 (D.nodePoints b) + Real.log (Fintype.card Db) *
        ∑ j, D.segmentLength j) := by
  have h1 : Real.log (Fintype.card (contractionDataOfTensorPower u θ φ x₀).ExtendedLabel) =
      n * Real.log (Fintype.card ExtendedLabel) := log_card_fin_fun2 ..
  have h2 : Real.log (Fintype.card (contractionDataOfTensorPower u θ φ x₀).Db) = n * Real.log (Fintype.card Db) := log_card_fin_fun2 ..
  simp only [Decoration.nodeEntropy, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem contraction_cluster_lower_bound (hD : D.Good ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card Db) + (Real.log (Fintype.card ExtendedLabel) - κ) * D.γ j / D.segmentLength j) (i : D.C) :
    κ * n * D.clusterWeight i ≤ (contractionDataOfTensorPower u θ φ x₀).componentEntropy i := by
  have h1 : Real.log (Fintype.card (contractionDataOfTensorPower u θ φ x₀).ExtendedLabel) =
      n * Real.log (Fintype.card ExtendedLabel) := log_card_fin_fun2 ..
  have h2 : Real.log (Fintype.card (contractionDataOfTensorPower u θ φ x₀).Db) = n * Real.log (Fintype.card Db) := log_card_fin_fun2 ..
  have h3 : ∀ j, Real.log (Fintype.card ((contractionDataOfTensorPower u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_card_fin_fun2 ..
  simp only [Decoration.componentEntropy, h1, h2, h3, PlanarGrowthData.clusterWeight, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.residueCount_pos j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.residueCount_pos j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end coordinate_product

theorem growth_le_half_support_integral (y : V → EuclideanPlane) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → labelHull y) :
    F.g (Subtype.val ∘ y') ≤ Flat.halfSupportIntegral y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => h.elim u, zero_div]
    exact halfSupport_nonneg y
  · exact (F.g_le_half_support_integral _).trans (halfSupport_mono_hull _ _ fun v => (y' v).2)

theorem exists_tensor_pow_growth_contraction {T : StructuralData B Z W V X} {y : V → EuclideanPlane} (h0 :
    T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y) (hD : D.Good ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.nodePoints b ⊆ labelHull y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y)),
      IsAdmissibleExtension F (fun b => convexHull ℝ (D.interpolatedPoints (fun j => t j) b)) ψ →
        e₀ + κ * totalIntegralDrop D (fun j => t j) ≤ ψ.val T (labelInHull y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : Decoration D (Fin n → Z) (Fin n → W), t.weightedLabelSum (T.scale2 n) ≠ 0 ∧ (∀ i,
        κ * n * D.clusterWeight i ≤ t.componentEntropy i) ∧
      ∑ b, t.nodeEntropy b + n * (e₀ - ε') ≤ F.val (mkLabeled (t.weightedLabelSum (T.scale2 n)) (D.extendedPositions y)) := by
  have hc : Convex ℝ (labelHull y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((halfSupport_congr_range y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (halfSupport_const 0))
  obtain ⟨l₀, hl₀⟩ := exists_uniform_excess_penalty F hD hc hR hγ hy T (labelInHull y) hκ (by positivity : 0 < ε' / 3) h
  have hLogBound28 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, hlPos, hKappaLe, hlBaseLe⟩ :=
    ((eventually_gt_atTop 0).and ((hLogBound28.eventually_ge_atTop κ).and (hLogBound28.eventually_ge_atTop l₀))).exists
  replace hKappaLe : κ ≤ Real.log l := hKappaLe
  replace hlBaseLe : l₀ ≤ Real.log l := hlBaseLe
  have hsum : 0 ≤ ∑ j, (D.segmentLength j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.residueCount_pos j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, hRho4⟩ : ∃ ρ > 0, ρ * ∑ j, (D.segmentLength j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.segmentLength j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := exists_growth_dimensions hD hKappaLe hρ
  have : NeZero l := ⟨hlPos.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := exists_functional_of_marginal_bound F.toTensorValuation Subtype.val hy
      (growth_le_half_support_integral F y) (labelInHull y v₀)
    (growth_model_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (regionGrowthPlacement hD hc hR (labelInHull y)) id)
    (Real.log l * ∑ b, halfSupportIntegral2 (D.nodePoints b) + Real.log m * ∑ j, D.segmentLength j + (e₀ -
        ε')) fun n u θ φ hn hφ hBound => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hBound
      have heq := contract_growth_model_tensor_pow T (regionGrowthPlacement hD hc hR (labelInHull y)) u θ hφ x₀
      have hact : (contractionDataOfTensorPower u θ φ x₀).weightedLabelSum (T.scale2 n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (contraction_cluster_lower_bound u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toTensorValuation.val_le_of_factorization Sum.inl _ _ (fun _ _ => 1) (contractionFiberMap u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [sum_contraction_node_cost, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have hEval := coe_region_growth_placement hD hc hR (labelInHull y)
      exact (congrArg (fun p => F.val (mkLabeled _ p)) hEval).trans_le h1.le
  obtain ⟨t, ht⟩ := exists_growth_model_val_bound F hD hc hR (ExtendedLabel := Fin l) (Db := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (labelInHull y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) hKappaLe hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.comap2 Sum.inl).ExtendsTensorValuation F.toTensorValuation Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right hlBaseLe (sum_nonneg fun b (_ : b ∈ univ) => valuation_excess_nonneg F hD hc hR hγ hψ' t b)
  linarith

theorem tensor_pow_tensor_pow_apply (T : StructuralData B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.scale2 q).scale2 n z w x = T.scale2 (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [StructuralData.scale2]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem graded_tensor_pow_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.scale2 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => tensorPow_ne_zero hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end AuxiliaryTheory.PlanarValuation.PlanarGrowth
