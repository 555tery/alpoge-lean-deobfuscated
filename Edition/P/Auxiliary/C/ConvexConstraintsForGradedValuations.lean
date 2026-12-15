/- Reading edition
Defines an infimum over graded valuations constrained by compact convex sets and proves
attainment, antitonicity, a uniform gap under shrinking, and approximation by finite
convex hulls.
-/

module

public import P.Auxiliary.G.GradedFamilyFunctionalEstimates
import P.Auxiliary.C.ConvexHausdorffApproximation
import P.Auxiliary.P.PositionFunctionalLipschitzBounds
import P.Auxiliary.T.TensorPowerRestrictionAmortization

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def labelHull (y : V → EuclideanPlane) : Set EuclideanPlane := convexHull ℝ (Set.range y)

def labelInHull (y : V → EuclideanPlane) (v : V) : labelHull y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsConvexBodyFamily (R : Set EuclideanPlane) (K : B → Set EuclideanPlane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def IsAdmissibleExtension (F : Flat) {R : Set EuclideanPlane} {G : ℝ} (K : B → Set EuclideanPlane) (ψ : GradedValuation R B G) : Prop :=
  ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) →
        ψ.I b pos ≤ halfSupportIntegral2 (K b)

def constrainedValue (F : Flat) (T : StructuralData B Z W V X) (y : V → EuclideanPlane) (K : B → Set EuclideanPlane) : ℝ :=
  sInf {r | ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ ∧ r = ψ.val T (labelInHull y)}

variable (F : Flat) {T : StructuralData B Z W V X} {y : V → EuclideanPlane}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem range_fiber_eq_fiber_image {R : Set EuclideanPlane} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = nodePositions node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem admissible_of_fiber_hull_bounds {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {ψ : GradedValuation R B G}
    (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ halfSupportIntegral2 (nodePositions node (Subtype.val ∘ pos) b)) :
    IsAdmissibleExtension F (fun b => convexHull ℝ (nodePositions node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have hNonzero : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (nodePositions node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have hSpec3 := TensorPowers.I_le_width_add_excess hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [range_fiber_eq_fiber_image] at hSpec3
  linarith [hI b]

theorem IsAdmissibleExtension.evaluation_bound {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K : B →
    Set EuclideanPlane} {ψ : GradedValuation R B G} (h : IsAdmissibleExtension F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlane) ∈ K (node a)) :
    HasLabelCostBound F.toTensorValuation T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b =>
        halfSupportIntegral2 (K b) := by
  intro M _ hM u θ hNonzero
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.height_le_pow_mul_sum _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.val_attach_eq_add_sum hG h0 y node pos hM (TensorPowers.nonempty_of_branch_restrict_ne_zero hNonzero)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem IsAdmissibleExtension.mono {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K K' : B →
    Set EuclideanPlane} {ψ : GradedValuation R B G} (h : IsAdmissibleExtension F K ψ)
    (hK : IsConvexBodyFamily R K) (hK' : IsConvexBodyFamily R K') (hSubset17 : ∀ b, K b ⊆ K' b) : IsAdmissibleExtension F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := exists_finite_approx2 (hK b).2.1.isBounded (hK b).1 hε
  have hNonzero : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have hSpec3 := TensorPowers.I_le_width_add_excess hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => hSubset17 b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at hSpec3
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem exists_admissible_of_ultralimit {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ →
    GradedValuation R B G)
    (hΨ : ∀ i, (Ψ i).ExtendsTensorValuation F.toTensorValuation Subtype.val id) {K : B → Set EuclideanPlane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ halfSupportIntegral2 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : GradedValuation R B G, IsAdmissibleExtension F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := GradedValuation.exists_ultralimit2 hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem eventually_inv_succ_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem constrained_value_le_val {K : B → Set EuclideanPlane} {ψ : GradedValuation (labelHull y) B
    (Flat.halfSupportIntegral y)} (h : IsAdmissibleExtension F K ψ) :
    constrainedValue F T y K ≤ ψ.val T (labelInHull y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.nonneg2 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem is_convex_body_family_const_hull [Nonempty V] : IsConvexBodyFamily (labelHull y) fun _ : B => labelHull y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_half_support_pos (hy : 0 < Flat.halfSupportIntegral y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, halfSupport_const] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem g_le_half_support_of_mem_hull (pos : A → labelHull y) : F.g (Subtype.val ∘ pos) ≤ Flat.halfSupportIntegral y := by
  rw [TensorPowers.g_eq_width_range, ← halfSupport_eq_halfPerimeter]
  exact halfSupport_mono_hull _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
include h0 hy

private theorem exists_extension_of_pow_bounds (node : A → B) (pos : A → labelHull y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, HasLabelCostBound F.toTensorValuation (T.scale2 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y),
        ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧ ψ.val T (labelInHull y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := nonempty_of_half_support_pos hy
  exists_functional_of_pow_bound F.toTensorValuation Subtype.val hy (fun _ _ _ =>
      g_le_half_support_of_mem_hull F) h0 (labelInHull y) node pos s r h

private theorem exists_admissible_extension {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → labelHull y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := TensorPowers.exists_tensorPow_placementBound F.toTensorValuation T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_extension_of_pow_bounds F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have hNonzero : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have hSpec3 := TensorPowers.I_le_width_add_excess hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := halfPerimeter_nonneg (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem exists_constrained_minimizer {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ ∧
        ψ.val T (labelInHull y) = constrainedValue F T y K := by
  obtain ⟨extension5, hAdmissible20⟩ := exists_admissible_extension F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ ∧
      ψ.val T (labelInHull y) < constrainedValue F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y),
      IsAdmissibleExtension F K ψ ∧ r = ψ.val T (labelInHull y)}) ⟨_, extension5, hAdmissible20,
          rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ hValEq14 using hseq
  obtain ⟨ψ, hψ, hle⟩ := exists_admissible_of_ultralimit F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (labelInHull y)
    (s := constrainedValue F T y K) fun ε hε => (eventually_inv_succ_le hε).mono fun i hi => by linarith [hValEq14 i]
  exact ⟨ψ, hψ, hle.antisymm (constrained_value_le_val F hψ)⟩

theorem constrained_value_antitone {K K' : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K)
    (hK' : IsConvexBodyFamily (labelHull y) K')
    (h : ∀ b, K b ⊆ K' b) : constrainedValue F T y K' ≤ constrainedValue F T y K := by
  obtain ⟨ψ, hψ, hValEq14⟩ := exists_constrained_minimizer F h0 hy hK
  exact hValEq14 ▸ constrained_value_le_val F (hψ.mono F hy hK hK' h)

theorem exists_binary_eval_near_hull_value {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.scale2 ν).weightedContraction u θ ≠ 0 ∧
    ν * (constrainedValue F T y (fun _ => labelHull y) - ε) ≤ F.val (mkLabeled ((T.scale2 ν).weightedContraction u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := nonempty_of_half_support_pos hy
  have hValuationBound := TensorPowers.tensorPow_val_le_of_bound F.toTensorValuation y fun ν hν u θ hθ hNonzero =>
      (hcon ν hν u θ hθ hNonzero).le
  let pos : B × V → labelHull y := fun a => labelInHull y a.2
  obtain ⟨ψ, hψ, hValEq14, hI⟩ := exists_extension_of_pow_bounds F h0 hy Prod.fst pos fun n =>
    TensorPowers.placementBound_of_val_le F.toTensorValuation y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (labelInHull y) pos ▸ g_le_half_support_of_mem_hull F (Sum.elim (labelInHull y) pos)) (hValuationBound n)
  have hFiberEqRange : ∀ b, nodePositions Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := admissible_of_fiber_hull_bounds F hy hψ Prod.fst_surjective pos fun b => by
    rw [hFiberEqRange, ← halfSupport_eq_halfPerimeter]
    exact hI b
  simp only [hFiberEqRange] at hadm
  have hle : constrainedValue F T y (fun _ => labelHull y) ≤ ψ.val T (labelInHull y) := constrained_value_le_val F hadm
  linarith

private theorem exists_family_of_approx_bounds {L : B → Set EuclideanPlane} (hL : IsConvexBodyFamily (labelHull y) L)
    (setFamily : ℕ → B → Set EuclideanPlane)
    (hKs : ∀ i, IsConvexBodyFamily (labelHull y) (setFamily i)) (hsub : ∀ i b, setFamily i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, constrainedValue F T y (setFamily i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, halfSupportIntegral2 (setFamily i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsConvexBodyFamily (labelHull y) K ∧ (∀ b, K b ⊆ L b) ∧ constrainedValue F T y K ≤ s ∧ ∑ b, halfSupportIntegral2 (K b) ≤ m := by
  choose K hK hApprox23 using fun b => TensorPowers.exists_ultralimit_convex (hyperfilter ℕ) (hL b).2.1 (fun i => setFamily i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ hValEq14 using fun i => exists_constrained_minimizer F h0 hy (hKs i)
    refine (exists_admissible_of_ultralimit F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (labelInHull y) (s := s) fun ε hε => (eventually_inv_succ_le hε).mono fun i hi => by
        linarith [hValEq14 i, hs i]).elim fun ψ hψ => (constrained_value_le_val F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [hApprox23 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := TensorPowers.I_le_add_card_mul_dist hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := halfPerimeter_le_of_near (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, hAllBounds⟩ := ((eventually_inv_succ_le hδ).and (eventually_all.2 fun b => hApprox23 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => halfPerimeter_le_of_near (hKs i b).2.1.isBounded hδ.le (hAllBounds b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem exists_minimal_total_support : ∃ K : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K ∧
    constrainedValue F T y K ≤ constrainedValue F T y (fun _ => labelHull y) ∧ ∀ K' : B → Set EuclideanPlane,
        IsConvexBodyFamily (labelHull y) K' →
      constrainedValue F T y K' ≤ constrainedValue F T y (fun _ => labelHull y) → ∑ b, halfSupportIntegral2 (K b) ≤ ∑ b,
          halfSupportIntegral2 (K' b) := by
  have hV := nonempty_of_half_support_pos hy
  let D : Set ℝ := {r | ∃ K : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K ∧
    constrainedValue F T y K ≤ constrainedValue F T y (fun _ => labelHull y) ∧ r = ∑ b, halfSupportIntegral2 (K b)}
  have hNonzero : D.Nonempty := ⟨_, _, is_convex_body_family_const_hull, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => halfPerimeter_nonneg (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt hNonzero
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose setFamily hKs hΦ hsum using hr
  obtain ⟨K, hK, -, hApproxBound, hKV⟩ := exists_family_of_approx_bounds F h0 hy is_convex_body_family_const_hull
      setFamily hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, hApproxBound, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem exists_optimal_family_with_gap : ∃ K : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K ∧
    constrainedValue F T y K = constrainedValue F T y (fun _ => labelHull y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlane,
      IsConvexBodyFamily (labelHull y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (K' b)) →
      constrainedValue F T y K + θ ≤ constrainedValue F T y K' := by
  have hV := nonempty_of_half_support_pos hy
  obtain ⟨K, hK, hΦ, hApproxSpec⟩ := exists_minimal_total_support F h0 hy
  refine ⟨K, hK, hΦ.antisymm (constrained_value_antitone F h0 hy hK is_convex_body_family_const_hull fun b =>
      (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose setFamily hKs hsub hMemA4 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, hApproxBound2, hV'⟩ := exists_family_of_approx_bounds F h0 hy hK setFamily hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, halfSupportIntegral2 (K b) - δ) fun i => by
      have h := hMemA4 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hApproxSpec K' hK' (hApproxBound2.trans hΦ)]

private theorem exists_approx_interpolated_extension {K P : B → Set EuclideanPlane} (hK : IsConvexBodyFamily
    (labelHull y) K) {c : B → EuclideanPlane} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasLabelCostBound F.toTensorValuation (T.scale2 n) y node (c ∘ node) (n * C) 0) (hTauNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, TensorPowers.contractToward (c b) τ '' K b ⊆ P b) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
      ψ.val T (labelInHull y) ≤ (1 - τ) * constrainedValue F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → labelHull y), (∀ a, (pos a : EuclideanPlane) ∈ P b) →
        ψ.I b pos ≤ halfSupportIntegral2 (P b) + η := by
  classical
  obtain ⟨extension5, hAdmissible20, hValEq14⟩ := exists_constrained_minimizer F h0 hy hK
  choose S hS hSK hV using fun b => exists_finite_approx2 (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : EuclideanPlane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let toRange : (Σ b, S b) → labelHull y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → labelHull y := fun a => ⟨TensorPowers.contractToward (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) hTauNonneg (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := exists_extension_of_pow_bounds F h0 hy Sigma.fst pos₁ (s := (1 - τ) * constrainedValue F T y K + τ * C)
    (r := fun b => (1 - τ) * halfSupportIntegral2 (K b)) fun n => by
      have h := TensorPowers.placementBound_convex_comb (hAdmissible20.evaluation_bound F hy
          (TensorPowers.tensorPow_ne_zero h0 n) (labelInHull y) Sigma.fst toRange hmem)
        (hC _ Sigma.fst n) hTauNonneg hτ1
      rw [extension5.pow, hValEq14, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have hNonzero : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      TensorPowers.contractToward (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have hSpec3 := TensorPowers.I_le_width_add_excess hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, TensorPowers.width_image_contractToward (S b).finite_toSet.isBounded (hS b) _ hτ1] at hSpec3
  nlinarith [hI b, hV b, mul_nonneg hTauNonneg hη.le]

private theorem constrained_value_interpolation_le {K P : B → Set EuclideanPlane} (hK : IsConvexBodyFamily
    (labelHull y) K) {c : B → EuclideanPlane} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasLabelCostBound F.toTensorValuation (T.scale2 n) y node (c ∘ node) (n * C) 0) (hTauNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, TensorPowers.contractToward (c b) τ '' K b ⊆ P b) :
    constrainedValue F T y P ≤ (1 - τ) * constrainedValue F T y K + τ * C := by
  choose Ψ hΨ hValEq14 hI using fun i : ℕ =>
    exists_approx_interpolated_extension F h0 hy hK hc hC hTauNonneg hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := exists_admissible_of_ultralimit F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (eventually_inv_succ_le hε).mono fun i hi => by linarith [hI i b A pos hp])
    (labelInHull y) fun ε hε => Eventually.of_forall fun i => (hValEq14 i).trans (le_add_of_nonneg_right hε.le)
  exact (constrained_value_le_val F hψ).trans hle

theorem exists_finite_hull_approximation {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlane, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlane) ⊆ K b) ∧
      constrainedValue F T y (fun b => convexHull ℝ (S b : Set EuclideanPlane)) ≤ constrainedValue F T y K + ε := by
  choose c hc hApproxFamily3 using fun b => TensorPowers.exists_center_contract_subset_hull (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hCPos, hC⟩ := TensorPowers.exists_tensorPow_placementBound F.toTensorValuation T y c
  have hCAddEpsPos : 0 < C + ε := by positivity
  have hTauNonneg : 0 < ε / (C + ε) := div_pos hε hCAddEpsPos
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one hCAddEpsPos).2 (le_add_of_nonneg_left hCPos)
  choose S hS hSK hHullApprox using fun b => hApproxFamily3 b _ hTauNonneg hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (constrained_value_interpolation_le F h0 hy hK hc hC hTauNonneg.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) hHullApprox).trans ?_⟩
  obtain ⟨ψ, -, hValEq14⟩ := exists_constrained_minimizer F h0 hy hK
  have hΦ : 0 ≤ constrainedValue F T y K := hValEq14 ▸ ψ.nonneg2 _ _
  have hDivMulCancel := div_mul_cancel₀ ε hCAddEpsPos.ne'
  nlinarith [mul_nonneg hTauNonneg.le hΦ, mul_pos hTauNonneg hε]
end

end AuxiliaryTheory.PlanarValuation
