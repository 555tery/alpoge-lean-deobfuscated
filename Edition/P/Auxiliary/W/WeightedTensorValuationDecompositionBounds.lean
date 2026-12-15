/- Reading edition
Defines weighted exponential tensor evaluations and bounds integral decompositions,
proving stability under addition, integer restriction, and tensor products together with
an asymptotic restriction lower bound.
-/

module

public import P.Auxiliary.E.ExponentialTensorValuationSumBound
public import P.Auxiliary.F.FirstMomentTensorValuationExtensions

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorValuationBounds
open TensorValuationExtension

theorem sum_eq_subtype_of_support {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure ComparisonData (P Z Ω : Type) [Fintype Ω] where
  O : GrowthClass
  F : TensorValuation P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.AsympMonotone O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ComparisonData
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ComparisonData P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (mkLabeled B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (mean2 D.F D.w D.σ (mkLabeled T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem G_pos : 0 < D.G := by linarith [D.F.g_nonneg2 (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem phi_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem phi_tensor {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensor2 B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem u_zero : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem u_of_ne_zero {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (mean2 D.F D.w D.σ (mkLabeled T id) / D.G) := by
  simp [u, h]

theorem u_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem u_mono_of_ratRestricts {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : RatRestricts S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.u_zero.trans_le (D.u_nonneg T)
  rw [D.u_of_ne_zero hS, D.u_of_ne_zero (h.ne_zero_of_ne_zero hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (TensorValuation.upper_companion _ h id) (D.nonneg ω)) D.G_pos.le

theorem u_tensor (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensor2 S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show tensor2 (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, u_zero, u_zero, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show tensor2 S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, u_zero, u_zero, mul_zero]
  rw [D.u_of_ne_zero (tensor_ne_zero hS hT), D.u_of_ne_zero hS, D.u_of_ne_zero hT, firstMoment_tensor _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem firstMoment_inl_eq_val (x : LabeledTensor P) : mean2 D.F D.w D.σ (mkLabeled x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem u_push_inl_eq_phi {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.u_of_ne_zero (push_ne_zero h _), firstMoment_push D.F D.σ (mkLabeled B Sum.inl), φ, ← D.firstMoment_inl_eq_val (mkLabeled B id)]
  rfl

def HasIntegralDecomposition (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem HasIntegralDecomposition.self (h : Integral T) : D.HasIntegralDecomposition T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem HasIntegralDecomposition.mono (h : D.HasIntegralDecomposition T r) (hr : r ≤ r') : D.HasIntegralDecomposition T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem HasIntegralDecomposition.nonneg2 (h : D.HasIntegralDecomposition T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.u_nonneg _).trans hu

theorem HasIntegralDecomposition.curve_coordinates_integral_over_x (h : D.HasIntegralDecomposition T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem HasIntegralDecomposition.add (h : D.HasIntegralDecomposition T r) (h' : D.HasIntegralDecomposition T' r') :
    D.HasIntegralDecomposition (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem HasIntegralDecomposition.of_intRestricts (h : D.HasIntegralDecomposition T r) (hW : IntRestricts W T) :
    D.HasIntegralDecomposition W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, IntRestricts (localApply (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (localApply_sum ..), fun j => (hres j).curve_coordinates_integral_over_x (hS j),
    (sum_le_sum fun j _ => D.u_mono_of_ratRestricts (hres j).upper_companion).trans hu⟩

protected theorem HasIntegralDecomposition.tensor2 (h : D.HasIntegralDecomposition T r) (hW : Integral W) :
    D.HasIntegralDecomposition (tensor2 T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => tensor2 (S j) W, funext fun z => by simp [tensor2, sum_mul], fun j => (hS j).tensor2 hW, ?_⟩
  simp only [u_tensor, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.u_nonneg W)

variable [Nonempty P]

theorem HasIntegralDecomposition.le {B : (∀ p, X p) → ℚ} (h : D.HasIntegralDecomposition T r) (hB : B ≠ 0) (hle :
    AsympRestricts D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_eq_subtype_of_support (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_eq_subtype_of_support (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, u_zero])] at hu
  have hsum := exp_val_le_sum_exp_weighted_val D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.G_pos
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.u_of_ne_zero j.2]
  rfl

theorem HasIntegralDecomposition.asymp_restricts_add {S S' : (∀ v, Y'' v) → ℚ} (h : D.HasIntegralDecomposition T r)
    (h' : D.HasIntegralDecomposition W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : AsympRestricts D.O S T) (hS' : AsympRestricts D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, AsympRestricts D.O (S + S') U ∧ D.HasIntegralDecomposition U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.HasIntegralDecomposition (R true) r := h.of_intRestricts (IntRestricts.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.HasIntegralDecomposition (R false) r' := h'.of_intRestricts (IntRestricts.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : RatRestricts T (R true) := RatRestricts.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : RatRestricts W (R false) := RatRestricts.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := AsympRestricts.sum_le_sigma (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.curve_coordinates_integral_over_x, r₂.ne_zero_of_ne_zero hW⟩,
        h₁.curve_coordinates_integral_over_x, r₁.ne_zero_of_ne_zero hT⟩)
    (Bool.forall_bool.2 ⟨hS'.trans_ratRestricts h₂.curve_coordinates_integral_over_x r₂,
        hS.trans_ratRestricts h₁.curve_coordinates_integral_over_x r₁⟩)
  obtain ⟨R', hR', hres⟩ := sigma_eq_sum (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.of_intRestricts (hres true)).add (h₂.of_intRestricts (hres false))⟩

end ComparisonData

end AuxiliaryTheory.TensorValuationBounds
