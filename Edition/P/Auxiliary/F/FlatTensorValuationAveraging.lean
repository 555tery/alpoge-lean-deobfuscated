/- Reading edition
Develops bounds for regrouped tensor copies and support integrals of sums of fiber
selections, and proves an averaging inequality for flat tensor valuations under translated
labels.
-/

module

public import P.Auxiliary.G.GradedFamilyFunctionalEstimates
public import P.Auxiliary.S.SpreadGainAndChainedConfigurations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FlatValuationAveraging
open Flat (halfSupportIntegral)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem replicated_tensor_apply (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    replicate3 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [replicate3, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def scheme_base_of_smooth_curve_inputs (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := replicate3 T A fun p => x (h p) p.1

theorem regrouped_tensor_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    scheme_base_of_smooth_curve_inputs h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [scheme_base_of_smooth_curve_inputs, replicated_tensor_apply T (Classical.arbitrary A)] using hx

theorem copied_val_le_regrouped_val {Q : Type} (F : TensorValuation Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (mkLabeled (replicate3 T A) (y ∘ h)) ≤ F.val (mkLabeled (scheme_base_of_smooth_curve_inputs h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.upper_companion (RatRestricts.sub2 (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (replicate3 T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, replicated_tensor_apply T a₀]
    refine ite_eq_right fun hCondition => hz fun p v a ha => ?_
    have h1 := hCondition v a
    have h2 := hCondition v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem support_integral_finset_sum {K : B → Set EuclideanPlane} (hK : ∀ b, (K b).Finite) (hNonzero : ∀ b,
    (K b).Nonempty) (s : Finset B) :
    halfSupportIntegral2 (∑ b ∈ s, K b) = ∑ b ∈ s, halfSupportIntegral2 (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, hNonzero b⟩
  induction s using Finset.induction_on with
  | empty => exact halfPerimeter_singleton 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, halfPerimeter_add (hK b).isBounded (hsum s).1.isBounded (hNonzero b) (hsum s).2, ih]

abbrev FiberSelection (node : A → B) : Type := ∀ b, {a // node a = b}

theorem nonempty_fiber_selection {node : A → B} (hn : Function.Surjective node) : Nonempty (FiberSelection node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem half_support_fiber_selection_sum [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → EuclideanPlane) : halfSupportIntegral (fun a : FiberSelection node => ∑ b, pos (a b)) = ∑ b,
        halfSupportIntegral2 (nodePositions node pos b) := by
  rw [halfSupport_eq_halfPerimeter, ← support_integral_finset_sum (K := nodePositions node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg halfSupportIntegral2 (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem flat_val_fiber_diagonal (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → EuclideanPlane)
    (pos : A → EuclideanPlane) (b : B) :
    G.val (mkLabeled (diagonalIndicator (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      halfSupportIntegral2 (nodePositions node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.val_uniform, G.g_eq_half_support_integral, halfSupport_eq_halfPerimeter]
  congr 2
  ext p
  simp [nodePositions]

theorem flat_val_le_average_translates (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → EuclideanPlane)
    (o : ι → EuclideanPlane) (meanDisplacement : V → EuclideanPlane) (hm : ∀ v, ∑ i, (y i v - o i) =
        (Fintype.card ι : ℝ) • meanDisplacement v) :
    Fintype.card ι * G.val (mkLabeled T meanDisplacement) ≤ ∑ i, G.val (mkLabeled T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.convexOn_val T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have hAverageEq : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = meanDisplacement := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have hValTranslate : ∀ i, G.val (mkLabeled T fun v => y i v + -o i) = G.val (mkLabeled T (y i)) := fun i =>
    G.val_translate (mkLabeled T (y i)) _
  simp only [hAverageEq, hValTranslate, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end AuxiliaryTheory.PlanarValuation.FlatValuationAveraging
