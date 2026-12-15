/- Reading edition
Combines uniform bounds for tensor power expansions with tagged support constructions to
establish asymptotic restrictions for finite sums and dependent direct sums of tensors.
-/

module

public import P.Auxiliary.T.TensorPowBinomialBoundedExpansion

@[expose] public section

open Finset

namespace AuxiliaryTheory

open ExponentialEstimates

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : GrowthClass}

omit [∀ v, Fintype (X v)] in
theorem AsympRestricts.eq_zero_of_restricts_zero {S : (∀ v, X v) → ℚ} (h : AsympRestricts O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, hTensorEstimate⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have hTensorPowZero : scale2 (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [scale2]
  have hz := hTensorEstimate fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [hTensorPowZero] at hz
  simp only [signedLocalApply, localApply, mul_zero, scale2, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem uniform_bounded_expansion_tensor_pow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 :
    T ≠ 0) (h : AsympRestricts O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.HoldsAbove fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (scale2 k S) (scale2 k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := coeffAbsSum_nonneg T
  refine ⟨r + coeffAbsSum2 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (GrowthClass.HoldsAbove.scale_transfer_props (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have hKNonneg : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (boundedExpansion_zero_acc_tensorPow _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((pow_le_exp_mul ht k).trans
      (by gcongr; linarith))
    rw [card_pi_fin_arrow, Nat.cast_pow]
    refine (pow_le_exp_mul hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem DisjointSupport.asymp_restricts_add {S T R : (∀ v, X v) → ℚ} (hA : DisjointSupport T R) (hT :
    Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : AsympRestricts O S T) : AsympRestricts O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := uniform_bounded_expansion_tensor_pow hT h0 h
  have hρ := coeffAbsSum_nonneg R
  refine AsympRestricts.of_exp_approx hTR (r + coeffAbsSum2 R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + coeffAbsSum2 R) (by linarith)).conj2
    ((O.holdsAbove_const_le 1).conj2 (O.holdsAbove_const_le (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := BoundedExpansion.compose_sum (θ := θ) (acc := 0) (S := scale2 n (S + R)) (W := 0) (S' :=
      fun k : Fin (n + 1) => tensorPowBinomTerm n k S R)
    (c := fun _ => θ) (fun x => by simp [tensorPow_add_eq_sum_binomTerm, mul_sum])
    fun k => hA.boundedExpansion_binomTerm hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (linear_le_exp_of_large (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem integral_finset_sum2 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem asymp_restricts_sum_of_tagged_support {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (hNone2 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (hSome2 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, AsympRestricts O (S i) (T i)) :
    AsympRestricts O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, AsympRestricts O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact AsympRestricts.of_ratRestricts (integral_finset_sum2 _ (hint _)) (by simpa using RatRestricts.refl2 _)
    | insert j s hj ih =>
      refine ih.trans (integral_finset_sum2 _ (hint _)) ?_
      have hPiecewiseEraseSum : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := integral_finset_sum2 univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hPiecewiseEraseSum] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hPiecewiseEraseSum,
        piecewise_eq_of_notMem _ _ _ hj]
      refine DisjointSupport.asymp_restricts_add ⟨fun v x => μ v x = some j, hSome2 j, fun x hx v hWitness => ?_⟩ (hT j).1 (hT j).2
        (integral_finset_sum2 _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((hSome2 i x hx v).symm.trans hWitness))
      · exact Option.some_ne_none j (hWitness.symm.trans (hNone2 i x hx v))
  simpa using key univ

def taggedTensor {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem tagged_tensor_int_restricts : IntRestricts (taggedTensor o g S) S :=
  IntRestricts.sub2 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [taggedTensor, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem tag_eq_of_tagged_tensor_ne_zero {z : ∀ v, Option ι × A v} (h : taggedTensor o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun hWitness => h (ite_eq_right fun hAll => hWitness (hAll v))

theorem tagged_tensor_apply_same_tag (a : ∀ v, A v) : taggedTensor o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem sum_restricts_sigma_of_integral {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, AsympRestricts O (S i) (T i)) : AsympRestricts O (∑ i, S i) (sigmaTensor T) := by
  have hD : Integral (sigmaTensor T) := Integral.sigmaTensor fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact AsympRestricts.of_ratRestricts hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => taggedTensor none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => taggedTensor (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => tagged_tensor_int_restricts.curve_coordinates_integral_over_x (hT i).1
  have back : ∀ i, RatRestricts (T i) (T' i) := fun i =>
    RatRestricts.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', tagged_tensor_apply_same_tag, Function.update_self]
  have main : AsympRestricts O (∑ i, S' i) (∑ i, T' i) :=
    asymp_restricts_sum_of_tagged_support (fun _ z => z.1) (fun i => tagged_tensor_int_restricts.curve_coordinates_integral_over_x (hS i))
      (fun i => ⟨hT' i, (back i).ne_zero_of_ne_zero (hT i).2⟩) (fun _ _ => tag_eq_of_tagged_tensor_ne_zero) (fun _ _ =>
          tag_eq_of_tagged_tensor_ne_zero)
      fun i => ((h i).trans_ratRestricts (hT' i) (back i)).ratRestricts_trans (hT' i) tagged_tensor_int_restricts.upper_companion
  refine (main.trans_ratRestricts hD (RatRestricts.sum_le_sigma fun i =>
      tagged_tensor_int_restricts.upper_companion)).ratRestricts_trans hD ?_
  refine RatRestricts.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', tagged_tensor_apply_same_tag]

theorem sum_asymp_restricts_sigma_tensor {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, AsympRestricts O (S i) (T i)) :
    AsympRestricts O (∑ i, S i) (sigmaTensor T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := exists_integral_scaling (controlledTensor u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (sum_restricts_sigma_of_integral (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).smul_left2 q).smul_left2 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem asymp_restricts_add {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : AsympRestricts O S (tensor2 (diagonalIndicator (A := Fin J) univ) T)) (h' : AsympRestricts O S'
        (tensor2 (diagonalIndicator (A := Fin J') univ) T)) :
    AsympRestricts O (S + S') (tensor2 (diagonalIndicator (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, AsympRestricts O R (tensor2 (diagonalIndicator (A := Fin 0) univ) T) → R = 0 := fun hR =>
    AsympRestricts.eq_zero_of_restricts_zero (Subsingleton.elim (tensor2 (diagonalIndicator (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := sum_asymp_restricts_sigma_tensor (S := fun b => cond b S S') (T := fun b => tensor2 (diagonalIndicator (A := A b) univ) T)
    (fun b => ⟨(integral_diagonal _).tensor2 hT, tensor_ne_zero (diagonal_ne_zero _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.trans_ratRestricts ((integral_diagonal _).tensor2 hT) (IntRestricts.upper_companion ?_)
  obtain ⟨D, hD, hres⟩ := sigma_eq_sum fun b => tensor2 (diagonalIndicator (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).of_tensor_diagonal
  have hsplit : sigmaTensor (fun b => tensor2 (diagonalIndicator (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (IntRestricts.sum2 fun p : Σ b, A b => hRT p.1 p.2).trans ((diagonal_le_of_card_le univ (by simp [A])).tensor2
      (IntRestricts.refl2 T))

end OrderDual

end AuxiliaryTheory
