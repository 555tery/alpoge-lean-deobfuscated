/- Reading edition
Establishes tensor, scaling, restriction, degeneration and finite-sum laws for asymptotic
and stabilized p-adic costs, then packages the stabilized cost as a tensor valuation.
-/

module

public import P.Auxiliary.P.PadicTensorDecompositionCosts
import P.Auxiliary.D.DiagonalProductTensorEquivalence
import P.Auxiliary.I.IntegralPadicApproximationByTruncation
import P.Auxiliary.P.PolynomialCoefficientDegenerationBounds
import P.Auxiliary.W.WeightedPolynomialTensorDegenerations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem DiagonalProductData.exists_equivalent_big_tensor {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → DiagonalProductData V) :
    ∃ w : DiagonalProductData V, Equivalent w.toTensor2 (bigTensor fun i => (z i).toTensor2) :=
        IsDiagonalEquiv.bigTensor fun i => .toTensor2 (z i)

section cl
variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hGPos3 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hGPos3

set_option linter.unusedSectionVars false

theorem asymptotic_cost_le (hT : Integral T) (h0 : T ≠ 0) : asymptoticValuation F ℓ G T y ≤ F.val (mkLabeled T y) := by
  have := Fact.mk hℓ
  refine PadicDecompBound.asymptotic_cost_le hGPos3 ?_ h0 one_pos
  simpa [F.pow] using PadicDecompBound.of_single (F := F) (G := G) (y := y) (PadicTensorBound.of_integral2 (ℓ := ℓ) (hT.scale2 1))

theorem asymptotic_valuation_mono (h : IntRestricts S T) (h0 : S ≠ 0) : asymptoticValuation F ℓ G S y ≤
    asymptoticValuation F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_tensor_pow_decomposition hGPos3 (h.upper_companion.ne_zero_of_ne_zero h0) ha
  exact (hd.of_intRestricts hGPos3 (h.scale2 n)).asymptotic_cost_le hGPos3 h0 hn

theorem asymptotic_cost_tensor_le (hS : S ≠ 0) (hT : T ≠ 0) : asymptoticValuation F ℓ G (tensor2 S T) y ≤
    asymptoticValuation F ℓ G S y + asymptoticValuation F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_tensor_pow_decomposition hGPos3 hS ha).and
        (eventually_tensor_pow_decomposition hGPos3 hT hb))).exists
  exact PadicDecompBound.asymptotic_cost_le hGPos3 (mul_add (n : ℝ) a b ▸ (h1.tensor2 hGPos3 h2).of_intRestricts hGPos3
      (tensorPow_tensor S T n).1) (tensor_ne_zero hS hT) hn

theorem asymptotic_cost_tensor_pow (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : asymptoticValuation F ℓ G (scale2 n T) y =
    n * asymptoticValuation F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := exists_tensor_pow_decomposition hGPos3 h0 ha
    refine PadicDecompBound.asymptotic_cost_le hGPos3 ?_ (tensorPow_ne_zero h0 n) hm
    rw [mul_left_comm]
    exact (hd.scale2 hGPos3 n).of_intRestricts hGPos3
      (IntRestricts.sub' (T := scale2 n (scale2 m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := exists_tensor_pow_decomposition hGPos3 (tensorPow_ne_zero h0 n) ha
    have := (hd.of_intRestricts hGPos3 (tensorPow_mul T m n).1).mul_asymptotic_cost_le hGPos3 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem asymptotic_cost_smul_le (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    asymptoticValuation F ℓ G (c • T) y ≤ asymptoticValuation F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := exists_tensor_pow_decomposition hGPos3 h0 ha
  refine PadicDecompBound.asymptotic_cost_le hGPos3 ?_ (smul_ne_zero hc h0) hn
  rw [show scale2 n (c • T) = c ^ n • scale2 n T from funext fun _ => by simp [scale2, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul hGPos3 (c ^ n)

theorem asymptotic_cost_smul (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : asymptoticValuation F ℓ G (c • T) y =
    asymptoticValuation F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (asymptotic_cost_smul_le hℓ hG hGPos3 h0 hc) ?_
  have := asymptotic_cost_smul_le hℓ hG hGPos3 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem asymptotic_cost_le_of_degeneration2 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h :
    IntDegeneratesWith A e S T) (h0 : S ≠ 0) :
    asymptoticValuation F ℓ G S y ≤ asymptoticValuation F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_tensor_pow_decomposition hGPos3 (h.ne_zero_of_ne_zero h0) ha
  have := hd.asymptotic_cost_le_of_degeneration hG hGPos3 (h.scale2 n) (tensorPow_ne_zero h0 n)
  rw [asymptotic_cost_tensor_pow hℓ hG hGPos3 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem eventually_exists_integral_approx (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, scale2 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (mkLabeled T y) - asymptoticValuation F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (mkLabeled U y) ≤ n * F.val (mkLabeled T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [eventually_tensor_pow_decomposition (F := F) (ℓ := ℓ) (y := y) hGPos3 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, hApproxBound⟩ :=
    hn.eventually_exists_integral_approx hG hGPos3 (hT.scale2 n) (n * (F.val (mkLabeled T y) - asymptoticValuation F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (hApproxBound h).trans_eq (by ring)⟩

private theorem asymptotic_cost_tensor_aux_le (hS : S ≠ 0) (hT : T ≠ 0) (hU : IsDiagonalEquiv U) :
    asymptoticValuation F ℓ G (tensor2 S (tensor2 T U)) y ≤ asymptoticValuation F ℓ G (tensor2 S T) y + F.val (mkLabeled U y) :=
  (asymptotic_valuation_mono hℓ hG hGPos3 (tensor_assoc2 S T U).2 (tensor_ne_zero hS (tensor_ne_zero hT hU.ne_zero_of_ne_zero))).trans
    ((asymptotic_cost_tensor_le hℓ hG hGPos3 (tensor_ne_zero hS hT) hU.ne_zero_of_ne_zero).trans
      (add_le_add le_rfl (asymptotic_cost_le hℓ hG hGPos3 hU.curve_coordinates_integral_over_x hU.ne_zero_of_ne_zero)))

omit hℓ hG hGPos3 in
private theorem le_stabilized_cost {a : ℝ} (h : ∀ z : DiagonalProductData V, a ≤ asymptoticValuation F ℓ G
    (tensor2 T z.toTensor2) y - F.val (mkLabeled z.toTensor2 y)) :
    a ≤ diagonalStabilizedCost F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem exists_common_stabilizing_tensor {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → diagonalStabilizedCost F ℓ G (T i) y < s) :
    ∃ w : DiagonalProductData V, ∀ i, T i ≠ 0 → asymptoticValuation F ℓ G (tensor2 (T i) w.toTensor2) y -
        F.val (mkLabeled w.toTensor2 y) < s := by
  let d (i : ι) (z : DiagonalProductData V) : ℝ := asymptoticValuation F ℓ G (tensor2 (T i) z.toTensor2) y -
      F.val (mkLabeled z.toTensor2 y)
  have hz (i : ι) : ∃ z : DiagonalProductData V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (le_stabilized_cost fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : DiagonalProductData V} (hw : Equivalent w.toTensor2 (tensor2 z.toTensor2 z'.toTensor2))
      (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := asymptotic_valuation_mono hℓ hG hGPos3 ((IntRestricts.refl2 (T i)).tensor2 hw.1)
        (tensor_ne_zero hi w.diagonal_product_ne_zero)
    have h2 := asymptotic_cost_tensor_aux_le hℓ hG hGPos3 hi z.diagonal_product_ne_zero (.toTensor2 z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.diagonal_product_ne_zero z'.diagonal_product_ne_zero)
    simp only [d]
    linarith
  have : IsTrans (DiagonalProductData V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (DiagonalProductData V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : DiagonalProductData V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (IsDiagonalEquiv.toTensor2 z).tensor2 (.toTensor2 z')
    ⟨w, key hw, key ⟨hw.1.trans (tensor_comm _ _).1, (tensor_comm _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : ShiftChainCondition F ℓ G y)
include ht

theorem stabilized_cost_le_candidate (h0 : T ≠ 0) (z : DiagonalProductData V) :
    diagonalStabilizedCost F ℓ G T y ≤ asymptoticValuation F ℓ G (tensor2 T z.toTensor2) y - F.val (mkLabeled z.toTensor2 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := asymptotic_valuation_mono hℓ hG hGPos3 (S := T x • w.toTensor2) (T := tensor2 T w.toTensor2)
      (IntRestricts.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.diagonal_product_ne_zero)
  rw [asymptotic_cost_smul hℓ hG hGPos3 w.diagonal_product_ne_zero hx] at h
  linarith [ht w]

private theorem stabilized_cost_le_aux_tensor (h0 : T ≠ 0) (hU : IsDiagonalEquiv U) :
    diagonalStabilizedCost F ℓ G T y ≤ asymptoticValuation F ℓ G (tensor2 T U) y - F.val (mkLabeled U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 w).trans
    (sub_le_sub_right (asymptotic_valuation_mono hℓ hG hGPos3 ((IntRestricts.refl2 T).tensor2 hw.1)
        (tensor_ne_zero h0 w.diagonal_product_ne_zero)) _)

theorem stabilized_cost_le_val (hT : Integral T) (h0 : T ≠ 0) : diagonalStabilizedCost F ℓ G T y ≤ F.val (mkLabeled T y) := by
  let z : DiagonalProductData V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := asymptotic_cost_le hℓ hG hGPos3 (hT.tensor2 z.curve_coordinates_integral_over_x)
      (tensor_ne_zero h0 z.diagonal_product_ne_zero)
  rw [F.mul _ _ y h0 z.diagonal_product_ne_zero] at h
  linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z]

theorem stabilized_cost_smul_prime (h0 : T ≠ 0) : diagonalStabilizedCost F ℓ G ((ℓ : ℚ) • T) y =
    diagonalStabilizedCost F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : DiagonalProductData V) : asymptoticValuation F ℓ G (tensor2 ((ℓ : ℚ) • T) z.toTensor2) y =
      asymptoticValuation F ℓ G (tensor2 T z.toTensor2) y - 1 := by
    rw [show tensor2 ((ℓ : ℚ) • T) z.toTensor2 = (ℓ : ℚ) • tensor2 T z.toTensor2 from funext fun _ => mul_assoc _ _ _,
      asymptotic_cost_smul hℓ hG hGPos3 (tensor_ne_zero h0 z.diagonal_product_ne_zero) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (le_stabilized_cost fun z => ?_)) (le_stabilized_cost fun z => ?_)
  · linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht (smul_ne_zero hc h0) z, key z]
  · linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z, key z]

theorem stabilized_cost_mono (h : IntRestricts S T) (h0 : S ≠ 0) : diagonalStabilizedCost F ℓ G S y ≤ diagonalStabilizedCost F ℓ G T y :=
  le_stabilized_cost fun z => (stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z).trans
    (sub_le_sub_right (asymptotic_valuation_mono hℓ hG hGPos3 (h.tensor2 (IntRestricts.refl2 _))
        (tensor_ne_zero h0 z.diagonal_product_ne_zero)) _)

theorem stabilized_cost_tensor_le (hS : S ≠ 0) (hT : T ≠ 0) :
    diagonalStabilizedCost F ℓ G (tensor2 S T) y ≤ diagonalStabilizedCost F ℓ G S y + diagonalStabilizedCost F ℓ G T y := by
  refine sub_le_iff_le_add.1 (le_stabilized_cost fun z => sub_le_comm.1 (le_stabilized_cost fun w => ?_))
  have h1 := stabilized_cost_le_aux_tensor hℓ hG hGPos3 ht (tensor_ne_zero hS hT) ((IsDiagonalEquiv.toTensor2 z).tensor2 (.toTensor2 w))
  have h2 := asymptotic_valuation_mono hℓ hG hGPos3 (S := tensor2 (tensor2 S T) (tensor2 z.toTensor2 w.toTensor2)) (T :=
      tensor2 (tensor2 S z.toTensor2) (tensor2 T w.toTensor2))
    (IntRestricts.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (tensor_ne_zero (tensor_ne_zero hS hT) (tensor_ne_zero z.diagonal_product_ne_zero w.diagonal_product_ne_zero))
  have h3 := asymptotic_cost_tensor_le hℓ hG hGPos3 (tensor_ne_zero hS z.diagonal_product_ne_zero)
      (tensor_ne_zero hT w.diagonal_product_ne_zero)
  rw [F.mul _ _ y z.diagonal_product_ne_zero w.diagonal_product_ne_zero] at h1
  linarith

theorem stabilized_cost_tensor_pow (n : ℕ) (h0 : T ≠ 0) : diagonalStabilizedCost F ℓ G (scale2 n T) y =
    n * diagonalStabilizedCost F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (le_stabilized_cost fun z => sub_nonneg.2 ((ht z).trans (asymptotic_valuation_mono
        hℓ hG hGPos3 ?_ z.diagonal_product_ne_zero)))
    · simpa [F.pow] using stabilized_cost_le_val hℓ hG hGPos3 ht (T := scale2 0 T) (fun _ =>
        ⟨1, by simp [scale2]⟩) (tensorPow_ne_zero h0 0)
    · exact IntRestricts.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensor2, scale2]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : DiagonalProductData V) := asymptotic_cost_tensor_pow hℓ hG hGPos3 (tensor_ne_zero h0 z.diagonal_product_ne_zero) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (le_stabilized_cost fun z => (div_le_iff₀' hn).2 ?_)) (le_stabilized_cost fun z => ?_)
  ·
    have h1 := stabilized_cost_le_aux_tensor hℓ hG hGPos3 ht (tensorPow_ne_zero h0 (n + 1)) ((IsDiagonalEquiv.toTensor2 z).scale2 (n + 1))
    have h2 := asymptotic_valuation_mono hℓ hG hGPos3 (tensorPow_tensor T z.toTensor2 (n + 1)).2
      (tensor_ne_zero (tensorPow_ne_zero h0 _) (tensorPow_ne_zero z.diagonal_product_ne_zero _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z) hn.le
    have h2 := asymptotic_valuation_mono hℓ hG hGPos3 (S := scale2 (n + 1) (tensor2 T z.toTensor2)) (T :=
        tensor2 (scale2 (n + 1) T) (tensor2 z.toTensor2 (scale2 n z.toTensor2)))
      ((tensorPow_tensor T z.toTensor2 (n + 1)).1.trans ((IntRestricts.refl2 _).tensor2
        (IntRestricts.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (tensorPow_ne_zero (tensor_ne_zero h0 z.diagonal_product_ne_zero) _)
    have h3 := asymptotic_cost_tensor_aux_le hℓ hG hGPos3 (tensorPow_ne_zero h0 (n + 1)) z.diagonal_product_ne_zero
        ((IsDiagonalEquiv.toTensor2 z).scale2 n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem stabilized_cost_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → diagonalStabilizedCost F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    diagonalStabilizedCost F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_common_stabilizing_tensor hℓ hG hGPos3 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 w
  have h2 := asymptotic_cost_sum_le (F := F) (ℓ := ℓ) (y := y) hGPos3 (fun i => tensor2 (T i) w.toTensor2) (s :=
      s + ε + F.val (mkLabeled w.toTensor2 y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [tensor2, h]))).le)
    (tensor_sum_left T w.toTensor2 ▸ tensor_ne_zero h0 w.diagonal_product_ne_zero)
  rw [tensor_sum_left] at h1
  linarith

theorem stabilized_cost_le_of_degeneration {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : IntDegeneratesWith A e S T) (h0 : S ≠ 0) :
    diagonalStabilizedCost F ℓ G S y ≤ diagonalStabilizedCost F ℓ G T y :=
  le_stabilized_cost fun z =>
    let ⟨_, hB⟩ := h.tensor_right z.toTensor2
    (stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z).trans
      (sub_le_sub_right (asymptotic_cost_le_of_degeneration2 hℓ hG hGPos3 hB (tensor_ne_zero h0 z.diagonal_product_ne_zero)) _)

theorem stabilized_cost_diagonal_unit {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    diagonalStabilizedCost F ℓ G (tensor2 T (diagonalIndicator (A := M) U)) y =
      diagonalStabilizedCost F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : IsDiagonalEquiv (diagonalIndicator (A := M) U) := .diagonalIndicator U
  rw [← F.val_uniform]
  refine le_antisymm ((stabilized_cost_tensor_le hℓ hG hGPos3 ht h0 hU.ne_zero_of_ne_zero).trans
    (add_le_add le_rfl (stabilized_cost_le_val hℓ hG hGPos3 ht hU.curve_coordinates_integral_over_x hU.ne_zero_of_ne_zero)))
        (le_stabilized_cost fun z => ?_)
  have h1 := stabilized_cost_le_aux_tensor hℓ hG hGPos3 ht h0 (hU.tensor2 (.toTensor2 z))
  have h2 := asymptotic_valuation_mono hℓ hG hGPos3 (tensor_assoc2 T (diagonalIndicator (A := M) U) z.toTensor2).2
    (tensor_ne_zero h0 (tensor_ne_zero hU.ne_zero_of_ne_zero z.diagonal_product_ne_zero))
  rw [F.mul _ _ y hU.ne_zero_of_ne_zero z.diagonal_product_ne_zero] at h1
  linarith

def primeLocalFunctional : WeightedValuationBounds V where
  val T := diagonalStabilizedCost F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.g_nonneg2 _
  le_bound U := ((ofFlat F y).le_bound U).trans hG
  mono := stabilized_cost_mono hℓ hG hGPos3 ht
  product2 := stabilized_cost_tensor_le hℓ hG hGPos3 ht
  pow := stabilized_cost_tensor_pow hℓ hG hGPos3 ht
  sum_le T _ := stabilized_cost_sum_le hℓ hG hGPos3 ht T
  val_le_of_degenerates_with := stabilized_cost_le_of_degeneration hℓ hG hGPos3 ht
  unit := stabilized_cost_diagonal_unit hℓ hG hGPos3 ht
end cl

end AuxiliaryTheory.PlanarValuation
