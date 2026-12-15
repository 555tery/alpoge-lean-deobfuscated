/- Reading edition
Defines finite ℓ-adic tensor decompositions with exponential valuation sums, proves
closure under sums, scalar multiplication, integral restrictions, and tensor products, and
relates them to their infimum regularized valuation.
-/

module

public import P.Auxiliary.P.PadicTensorBoundsAndIntegralScaling

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def PadicDecompBound (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, PadicTensorBound ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem tensor_sum_right {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    tensor2 S (∑ j, t j) = ∑ j, tensor2 S (t j) := funext fun z => by simp [tensor2, mul_sum]

theorem tensor_sum_left {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensor2 (∑ j, t j) T = ∑ j, tensor2 (t j) T := funext fun z => by simp [tensor2, sum_mul]

namespace PadicDecompBound

theorem of_fintype_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, PadicTensorBound ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) ≤ Real.exp (r / G)) : PadicDecompBound F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (mkLabeled (t j) y) - m j) / G)).trans_le hr⟩

theorem topPath (r : ℝ) : PadicDecompBound F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem of_single {m : ℤ} (h : PadicTensorBound ℓ m S) : PadicDecompBound F ℓ G y S (F.val (mkLabeled S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem exists_bound (S : (∀ v, X v) → ℚ) : ∃ r, PadicDecompBound F ℓ G y S r :=
  let ⟨_, hm⟩ := exists_padic_bound (ℓ := ℓ) S
  ⟨_, of_single hm⟩

theorem sum2 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, PadicDecompBound F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : PadicDecompBound F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine of_fintype_sum _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (hGPos3 : 0 < G)
include hGPos3

theorem mono (h : PadicDecompBound F ℓ G y S r) (hr : r ≤ s) : PadicDecompBound F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hGPos3.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, PadicTensorBound ℓ m t → PadicTensorBound ℓ (m + k) (L t))
    (hc : ∀ t, F.val (mkLabeled (L t) y) ≤ F.val (mkLabeled t y) + c) (h : PadicDecompBound F ℓ G y T r) :
    PadicDecompBound F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ hGPos3.le
  push_cast
  linarith [hc (t j)]

theorem of_intRestricts (h : IntRestricts S T) (hT : PadicDecompBound F ℓ G y T r) : PadicDecompBound F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = localApply (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map hGPos3 (localApply fun v a b => (A v a b : ℚ)) (fun _ => localApply_sum _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.localApply A) fun t => by simpa using F.upper_companion ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : PadicDecompBound F ℓ G y S r) : PadicDecompBound F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using topPath r
  simpa [sub_eq_add_neg] using h.map hGPos3 (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem tensor2 (hS : PadicDecompBound F ℓ G y S r) (hT : PadicDecompBound F ℓ G y T s) :
    PadicDecompBound F ℓ G y (tensor2 S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [tensor_sum_left]
  refine sum2 (w := fun j => s + (F.val (mkLabeled (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map hGPos3 (tensor2 (t j)) (fun _ => tensor_sum_right _) (fun k u hu => add_comm (m j) k ▸ (hm j).tensor2 hu)
      fun u => (F.val_prod_le_add _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem of_eq_one (h : ∀ x, S x = 1) : PadicDecompBound F ℓ G y S 0 := by
  have h1 : PadicDecompBound F ℓ G y (scale2 0 S) 0 := by
    simpa [F.pow] using of_single (F := F) (G := G) (y := y)
      (PadicTensorBound.of_integral2 (ℓ := ℓ) (S := scale2 0 S) fun _ => ⟨1, by simp [scale2]⟩)
  exact h1.of_intRestricts hGPos3 (IntRestricts.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, scale2])

private theorem finset_prod2 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, PadicDecompBound F ℓ G y (T i) (r i)) (s : Finset ι) :
    PadicDecompBound F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact of_eq_one hGPos3 fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).tensor2 hGPos3 ih).of_intRestricts hGPos3 (IntRestricts.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, PadicDecompBound F ℓ G y (T i) (r i)) :
    PadicDecompBound F ℓ G y (bigTensor T) (∑ i, r i) := finset_prod2 hGPos3 h univ

protected theorem scale2 (h : PadicDecompBound F ℓ G y S r) (n : ℕ) : PadicDecompBound F ℓ G y (scale2 n S) (n * r) := by
  simpa [tensorPow_eq_bigTensor] using PadicDecompBound.bigTensor hGPos3 (X := fun _ : Fin n => X) fun _ => h

theorem neg_padicValRat_le (h : PadicDecompBound F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := exists_bound_le_val_sum hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (mkLabeled (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hGPos3] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.nonneg2 (mkLabeled (t j) y)]

end PadicDecompBound

section endpointCutWeight
variable (hGPos3 : 0 < G)
include hGPos3

private theorem of_log_sum_exp {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, PadicTensorBound ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    PadicDecompBound F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hGPos3.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem PadicDecompBound.infVal_le (h : PadicDecompBound F ℓ G y S r) (h0 : S ≠ 0) : padicDecompositionCost F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (of_log_sum_exp hGPos3 (fun j => (hm' j).2) h0).neg_padicValRat_le hGPos3 hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (mkLabeled (t j) y) - m j) / G), ← le_div_iff₀' hGPos3,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem of_infVal_lt (h0 : S ≠ 0) (h : padicDecompositionCost F ℓ G S y < r) : PadicDecompBound F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := exists_padic_bound (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (of_log_sum_exp hGPos3 (fun j => (hm j).2) h0).mono hGPos3 hlt.le

end endpointCutWeight
end AuxiliaryTheory.PlanarValuation
