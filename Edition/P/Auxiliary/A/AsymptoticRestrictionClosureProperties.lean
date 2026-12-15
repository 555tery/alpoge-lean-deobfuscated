/- Reading edition
Shows asymptotic restriction is implied by exact restriction and is stable under scaling,
composition with exact restrictions, tensor powers, and amortized power arguments, giving
monotonicity of asymptotically monotone valuations.
-/

module

public import P.Auxiliary.T.TensorPowerExponentialEstimates

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open ExponentialEstimates

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : GrowthClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem AsympRestricts.of_ratRestricts (hT : Integral T) (h : RatRestricts S T) : AsympRestricts O S T := by
  obtain ⟨H, h⟩ := h.exists_height
  have hH := zero_le_one.trans h.one_le_height
  refine AsympRestricts.of_exp_approx hT (H + coeffAbsSum2 S) fun η hη => (O.holdsAbove_const_le 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + coeffAbsSum2 S) * n) :=
    (pow_le_exp_mul hH n).trans (by gcongr; linarith [coeffAbsSum_nonneg S])
  have h2 : coeffAbsSum2 (scale2 n S) ≤ Real.exp ((H + coeffAbsSum2 S) * n) :=
      (coeffAbsSum_tensorPow_le_exp n S).trans (by gcongr; linarith)
  exact (((h.scale2 n).mono h1).to_boundedExpansion (fun x => (abs_coeff_le_coeffAbsSum _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem AsympRestricts.trans (hU : Integral U) (h : AsympRestricts O S T) (h' : AsympRestricts O T U) :
    AsympRestricts O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have hBNonneg : 0 ≤ b := Nat.cast_nonneg _
  refine AsympRestricts.of_exp_approx hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (GrowthClass.HoldsAbove.scale_same_index (GrowthClass.HoldsAbove.conj2 (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨hCLeN3, h, h'⟩ θ
  obtain ⟨J, hIndexJ, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_pi_fin_arrow, Nat.cast_pow]
    exact pow_le_exp_mul hBNonneg n
  have key := BoundedExpansion.compose_sum (S' := fun j => signedLocalApply (A j) (scale2 n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).signedLocalApply (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans hCLeN3
  have hNLe5 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have hEtaBound11 : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have hEtaMulNNonneg : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right hIndexJ (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_neg_add_exp_neg_le (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right hIndexJ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem AsympRestricts.smul_left2 (h : AsympRestricts O S T) (c : ℚ) : AsympRestricts O (c • S) T := by
  refine fun η hη => GrowthClass.HoldsAbove.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hIndexJ, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, hIndexJ, A, e, W, fun x => ?_⟩
  have : scale2 n (c • S) x = c ^ n * scale2 n S x := by simp [scale2, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem AsympRestricts.ratRestricts_trans (hU : Integral U) (h : RatRestricts S T) (h' : AsympRestricts O T U) :
    AsympRestricts O S U := by
  obtain ⟨q, hq, hT⟩ := exists_integral_scaling T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := RatRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (AsympRestricts.of_ratRestricts hT (h.trans h1)).trans hU (h'.smul_left2 q)

theorem AsympRestricts.trans_ratRestricts (hU : Integral U) (h : AsympRestricts O S T) (h' : RatRestricts T U) : AsympRestricts O S U :=
  h.trans hU (AsympRestricts.of_ratRestricts hU h')

protected theorem AsympRestricts.tensor2 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : AsympRestricts O S T) :
    AsympRestricts O (tensor2 S U) (tensor2 T U) := by
  have hu := coeffAbsSum_nonneg U
  refine fun η hη => (GrowthClass.HoldsAbove.scale_same_index (h η hη) (K := 1 + coeffAbsSum2 U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, hIndexJ, hA⟩ := hn θ
  have h1 := hA.tensor2 (hU.scale2 n) fun z => (abs_coeff_le_coeffAbsSum _ z).trans (coeffAbsSum_tensorPow_le_exp n U)
  refine ⟨J, hIndexJ, (h1.rename _ _ (tensorPow_tensor2 n S U) (tensorPow_tensor2 n T U)).mono ?_⟩
  have : coeffAbsSum2 U * n ≤ coeffAbsSum2 U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem AsympRestricts.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : AsympRestricts O S T) :
    AsympRestricts O (push f S) (push f T) := by
  refine fun η hη => GrowthClass.HoldsAbove.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hIndexJ, hA⟩ := hn θ
  exact ⟨J, hIndexJ, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem AsympRestricts.scale2 (h : AsympRestricts O S T) (k : ℕ) : AsympRestricts O (scale2 k S) (scale2 k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact AsympRestricts.of_ratRestricts (fun _ => ⟨1, by simp [scale2]⟩) (RatRestricts.sub' (fun _ _ =>
      Fin.elim0) fun _ => by simp [scale2])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (GrowthClass.HoldsAbove.scale_transfer_props (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, hIndexJ, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, hIndexJ.trans_eq ?_, (hA.rename _ _ (tensorPow_tensorPow n k S) (tensorPow_tensorPow n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem approx_of_nested_power {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, BoundedExpansion θ acc J H (scale2 l (scale2 m S)) T) (θ : ℝ) :
    BoundedExpansion θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (scale2 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := exists_tensorPow_mul_add_split l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := BoundedExpansion.compose_sum (θ := θ) (acc := 0) (S := scale2 (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * scale2 l (scale2 m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * scale2 r S x₀) (fun x => ?_) fun x₀ => (h _).sub2 (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_pi_fin_arrow, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, hCoordNe⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, hCoordNe])]
      simp

theorem AsympRestricts.of_amortized_power_diagonal (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      AsympRestricts O (scale2 m S) (tensor2 (diagonalIndicator (A := Fin J) univ) (scale2 m T))) : AsympRestricts O S T := by
  have ht := coeffAbsSum_nonneg T
  refine AsympRestricts.of_exp_approx hT (coeffAbsSum2 T) fun η hη => ?_
  have hEtaBound11 : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, hIndexJ, h⟩ := h _ hEtaBound11
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have hNNonneg : 0 ≤ N := by positivity
  refine ((GrowthClass.HoldsAbove.scale_transfer_props (h _ hEtaBound11) (K := 4 * m) (by linarith)).conj2
    ((O.holdsAbove_const_le N).conj2 (O.holdsAbove_const_le (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨hCLeN3, h⟩, hNAux, hNSpec⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hMLeMulC : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have hPowRLeN : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have hExpEstimate : ∀ θ, BoundedExpansion θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (coeffAbsSum2 T * n)) (scale2 l (scale2 m S)) (scale2 n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : SignedDyadicApprox θ _ J' (scale2 l (scale2 m S)) (tensor2 (diagonalIndicator (A := Fin l →
        Fin J) univ) (scale2 l (scale2 m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [tensorPow_tensor2, Equiv.apply_symm_apply, tensorPow_diagonalIndicator]
    have h2 : coeffAbsSum2 (scale2 l (scale2 m T)) ≤ Real.exp (coeffAbsSum2 T * (l * m : ℕ)) := by
      rw [coeffAbsSum_tensorPow, coeffAbsSum_tensorPow, ← pow_mul']
      exact pow_le_exp_mul ht _
    have h3 : HeightRestricts (coeffAbsSum2 T ^ r) (scale2 l (scale2 m T)) (scale2 n T) := by
      simpa [hn] using (tensorPow_mul T l m).2.intRestricts_trans (HeightRestricts.power_le_power hT h0
          (abs_coeff_le_coeffAbsSum T) (Nat.le_add_right _ r))
    refine ((h1.transfer_tensor_factor (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hEtaBound11.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg hIndexJ l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_exp_mul ht r) (Real.exp_pos _).le
  refine (approx_of_nested_power hExpEstimate θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (hPowRLeN.trans (hNAux.trans (self_le_exp _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' hEtaBound11] at hNSpec
    refine (mul_le_mul_of_nonneg_right (hPowRLeN.trans (hNSpec.trans (self_le_exp _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem TensorValuation.AsympMonotone.le {P : Type} {F : TensorValuation P} (hF : F.AsympMonotone O) (hT :
    Integral T) (h0 : T ≠ 0) (h : AsympRestricts O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := hF S T y hS hT hS0 h0 h

end AuxiliaryTheory
