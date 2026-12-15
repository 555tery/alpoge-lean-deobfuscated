/- Reading edition
Extracts bounded polynomial relations over independent parameters and reduces powers using
a common denominator to obtain quantitative algebraic dependence.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial Finset ArithmeticCore.UniformSelection.PolyNorms

private theorem aeval_eq_sum_option_equiv_left_coeff {τ K : Type} [CommRing K] (y : τ → K) (x : K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim x y) H =
      ∑ i ∈ range ((optionEquivLeft ℤ τ H).natDegree + 1), aeval y ((optionEquivLeft ℤ τ H).coeff i) * x ^ i := by
  have h : aeval (fun o : Option τ => o.elim x y) H =
      Polynomial.eval₂ (aeval y).toRingHom x (optionEquivLeft ℤ τ H) := by
    induction H using MvPolynomial.induction_on with
    | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
    | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
    | mul_X p o hp =>
      cases o with
      | none => simp [hp, Polynomial.eval₂_mul]
      | some i => simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_some]
  rw [h, Polynomial.eval₂_eq_sum_range]
  rfl

private theorem eq_zero_of_aeval_int_eq_zero {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {P : MvPolynomial τ ℤ} (hP : aeval y P = 0) : P = 0 := by
  have h := hy.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) P) (by rw [aeval_map_algebraMap]; exact hP)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h)

private theorem coeff_l1_norm_coeff_option_equiv_left_le2 {τ : Type} (H : MvPolynomial (Option τ) ℤ) (i : ℕ) :
    coeffNatAbsSum5 ((optionEquivLeft ℤ τ H).coeff i) ≤ coeffNatAbsSum5 H := by
  classical
  unfold coeffNatAbsSum5
  have hinj : Set.InjOn (fun m : τ →₀ ℕ => m.optionElim i) ((optionEquivLeft ℤ τ H).coeff i).support := by
    intro m _ m' _ h
    ext x
    simpa using congrArg (fun f : Option τ →₀ ℕ => f (some x)) h
  calc ∑ m ∈ ((optionEquivLeft ℤ τ H).coeff i).support, (((optionEquivLeft ℤ τ H).coeff i).coeff m).natAbs
      = ∑ s ∈ ((optionEquivLeft ℤ τ H).coeff i).support.image (fun m => m.optionElim i), (H.coeff s).natAbs := by
        rw [sum_image hinj]
        exact sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ s ∈ H.support, (H.coeff s).natAbs := by
        refine sum_le_sum_of_subset (fun s hs => ?_)
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem exists_bounded_relation_of_alg_of_size {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : AlgOfSize2 g y x) : ∃ (d : ℕ) (p : ℕ → MvPolynomial τ ℤ), 0 < d ∧ d ≤ g ∧
      (∀ i, (p i).totalDegree ≤ g ∧ coeffNatAbsSum5 (p i) ≤ 2 ^ g) ∧ aeval y (p d) ≠ 0 ∧
      ∑ i ∈ range (d + 1), aeval y (p i) * x ^ i = 0 := by
  obtain ⟨H, hHNonneg, ⟨hIndexWeightEq, hLamBound2⟩, homogeneousEvaluation⟩ := hx
  set W := optionEquivLeft ℤ τ H with hW
  have hWNeZero : W ≠ 0 := by simpa [hW] using hHNonneg
  have hlead : aeval y W.leadingCoeff ≠ 0 := fun h =>
    hWNeZero (Polynomial.leadingCoeff_eq_zero.1 (eq_zero_of_aeval_int_eq_zero hy h))
  have hsum := aeval_eq_sum_option_equiv_left_coeff y x H
  rw [homogeneousEvaluation] at hsum
  refine ⟨W.natDegree, W.coeff, ?_, ?_, fun i => ⟨?_, ?_⟩, hlead, hsum.symm⟩
  · rcases Nat.eq_zero_or_pos W.natDegree with h | h
    · exfalso
      rw [h] at hsum
      simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at hsum
      exact hlead (by rw [Polynomial.leadingCoeff, h]; exact hsum.symm)
    · exact h
  · rw [hW, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans hIndexWeightEq
  · exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans hIndexWeightEq
  · exact (coeff_l1_norm_coeff_option_equiv_left_le2 H i).trans hLamBound2

private theorem coeff_l1_norm_sub_le {τ : Type} (P Q : MvPolynomial τ ℤ) : coeffNatAbsSum5 (P - Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  rw [sub_eq_add_neg]
  exact (coeff_l1_norm_add_le _ _).trans (by rw [coeff_l1_norm_neg])

private theorem exists_bounded_scaled_pow_reduction2 {τ K : Type} [CommRing K] (y : τ → K) (x : K) {g d : ℕ} (p : ℕ → MvPolynomial τ ℤ)
    (hd : 0 < d) (hp : ∀ i, (p i).totalDegree ≤ g ∧ coeffNatAbsSum5 (p i) ≤ 2 ^ g)
    (hrel : ∑ i ∈ range (d + 1), aeval y (p i) * x ^ i = 0) (k : ℕ) :
    ∃ c : ℕ → MvPolynomial τ ℤ, (∀ j, (c j).totalDegree ≤ k * g ∧ coeffNatAbsSum5 (c j) ≤ 2 ^ ((g + 1) * k)) ∧
      aeval y (p d) ^ k * x ^ k = ∑ j ∈ range d, aeval y (c j) * x ^ j := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hSumZero3 : ∑ j ∈ range (e + 1), aeval y (p j) * x ^ j = -(aeval y (p (e + 1)) * x ^ (e + 1)) := by
    rw [sum_range_succ] at hrel
    linear_combination hrel
  induction k with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs <;> simp [coeff_l1_norm_one, coeff_l1_norm_zero]
    · rw [sum_range_succ']
      simp
  | succ k ih =>
    obtain ⟨c, hc, heq⟩ := ih
    set a := p (e + 1)
    refine ⟨fun j => (if j = 0 then 0 else a * c (j - 1)) - c e * p j, fun j => ⟨?_, ?_⟩, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · split_ifs
        · simp
        · refine (totalDegree_mul _ _).trans ?_
          have := (hp (e + 1)).1
          have := (hc (j - 1)).1
          nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        have := (hp j).1
        have := (hc e).1
        nlinarith
    · refine (coeff_l1_norm_sub_le _ _).trans ?_
      have h1 : coeffNatAbsSum5 (if j = 0 then 0 else a * c (j - 1)) ≤ 2 ^ g * 2 ^ ((g + 1) * k) := by
        split_ifs
        · simp [coeff_l1_norm_zero]
        · exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (hp (e + 1)).2 (hc (j - 1)).2)
      have h2 : coeffNatAbsSum5 (c e * p j) ≤ 2 ^ ((g + 1) * k) * 2 ^ g :=
        (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (hc e).2 (hp j).2)
      have h3 : 2 ^ ((g + 1) * (k + 1)) = 2 * (2 ^ g * 2 ^ ((g + 1) * k)) := by
        rw [show (g + 1) * (k + 1) = (g + 1) * k + g + 1 by ring, pow_succ, pow_add]
        ring
      rw [h3]
      linarith
    · have h1 : ∀ j, aeval y ((if j = 0 then 0 else a * c (j - 1)) - c e * p j) * x ^ j =
          (if j = 0 then 0 else aeval y a * aeval y (c (j - 1)) * x ^ j) - aeval y (c e) * (aeval y (p j) * x ^ j) := by
        intro j
        split_ifs <;> simp [map_sub, map_mul] <;> ring
      rw [sum_congr rfl (fun j _ => h1 j), sum_sub_distrib, ← mul_sum, hSumZero3, sum_range_succ']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      calc aeval y a ^ (k + 1) * x ^ (k + 1) = aeval y a * x * (aeval y a ^ k * x ^ k) := by ring
        _ = aeval y a * x * ∑ j ∈ range (e + 1), aeval y (c j) * x ^ j := by rw [heq]
        _ = ∑ j ∈ range e, aeval y a * aeval y (c j) * x ^ (j + 1) -
              aeval y (c e) * -(aeval y a * x ^ (e + 1)) := by
          rw [sum_range_succ, mul_add, mul_sum]
          rw [show aeval y (c e) * -(aeval y a * x ^ (e + 1)) = -(aeval y a * x * (aeval y (c e) * x ^ e)) by ring]
          rw [sub_neg_eq_add]
          congr 1
          exact sum_congr rfl fun j _ => by ring

private theorem exists_common_denominator_reductions {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : AlgOfSize2 g y x) (D : ℕ) : ∃ (a : MvPolynomial τ ℤ) (f : ℕ → ℕ → MvPolynomial τ ℤ),
      aeval y a ≠ 0 ∧ (∀ k j, (f k j).totalDegree ≤ (g + 1) * D ∧ coeffNatAbsSum5 (f k j) ≤ 2 ^ ((g + 1) * D)) ∧
      ∀ k ≤ D, aeval y a ^ D * x ^ k = ∑ j : Fin g, aeval y (f k j) * x ^ (j : ℕ) := by
  classical
  obtain ⟨d, p, hd, third_joint_of_generation_and_bounds, hp, ha, hrel⟩ := exists_bounded_relation_of_alg_of_size hy hx
  choose c hc heq using exists_bounded_scaled_pow_reduction2 y x p hd hp hrel
  refine ⟨p d, fun k j => if k ≤ D ∧ j < d then p d ^ (D - k) * c k j else 0, ha, fun k j => ?_, fun k hk => ?_⟩
  · dsimp only
    split_ifs with h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h.1
      rw [Nat.add_sub_cancel_left]
      constructor
      · refine (totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_pow (p d) r
        have h2 := (hp d).1
        have h3 := (hc k j).1
        have h4 : r * (p d).totalDegree ≤ r * g := Nat.mul_le_mul_left r h2
        nlinarith
      · refine (coeff_l1_norm_mul_le _ _).trans ?_
        have h1 : coeffNatAbsSum5 (p d ^ r) ≤ 2 ^ (g * r) :=
          (coeff_l1_norm_pow_le _ _).trans ((Nat.pow_le_pow_left (hp d).2 r).trans (by rw [← pow_mul]))
        calc coeffNatAbsSum5 (p d ^ r) * coeffNatAbsSum5 (c k j) ≤ 2 ^ (g * r) * 2 ^ ((g + 1) * k) := Nat.mul_le_mul h1 (hc k j).2
          _ = 2 ^ (g * r + (g + 1) * k) := by rw [pow_add]
          _ ≤ 2 ^ ((g + 1) * (k + r)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    · simp [coeff_l1_norm_zero]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Fin.sum_univ_eq_sum_range (fun j => aeval y (if k ≤ k + r ∧ j < d then p d ^ (k + r - k) * c k j else 0) * x ^ j)]
    rw [← sum_subset (range_subset_range.2 third_joint_of_generation_and_bounds) (fun j _ hj => by
      simp only [show ¬(k ≤ k + r ∧ j < d) from fun h => hj (mem_range.2 h.2), ↓reduceIte, map_zero, zero_mul])]
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm (aeval y (p d) ^ k), mul_assoc, heq k, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjBound2 := mem_range.1 hj
    simp only [Nat.le_add_right, hjBound2, and_self, ↓reduceIte, map_mul, map_pow, mul_assoc]

attribute [local instance] Matrix.seminormedAddCommGroup in
private theorem exists_small_nonzero_int_kernel_vector {ρ β : Type} [Fintype ρ] [Fintype β] (M : Matrix ρ β ℤ) (S : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ S) (h0 : 0 < Fintype.card ρ) (h2 : 2 * Fintype.card ρ ≤ Fintype.card β) :
    ∃ t : β → ℤ, t ≠ 0 ∧ M.mulVec t = 0 ∧ ∀ j, (t j).natAbs ≤ Fintype.card β * 2 ^ S := by
  obtain ⟨t, hScalarCondition, htBound, hn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M (by omega) h0
  refine ⟨t, hScalarCondition, htBound, fun j => ?_⟩
  have hS : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
  have hA : ‖M‖ ≤ 2 ^ S := (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    have h : ((M i j).natAbs : ℝ) ≤ 2 ^ S := by exact_mod_cast hM i j
    rwa [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs] at h
  have hn1 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast (by omega : 1 ≤ Fintype.card β)
  have hbase : (1 : ℝ) ≤ Fintype.card β * max 1 ‖M‖ := one_le_mul_of_one_le_of_one_le hn1 (le_max_left _ _)
  have h2' : (2 : ℝ) * Fintype.card ρ ≤ Fintype.card β := by exact_mod_cast h2
  have hExp : (Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have ht : ‖t‖ ≤ Fintype.card β * 2 ^ S := hn.trans ((Real.rpow_le_rpow_of_exponent_le hbase hExp).trans
    (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (max_le hS hA) (by positivity)))
  have derivation_kernel_bound : |((t j : ℤ) : ℝ)| ≤ Fintype.card β * 2 ^ S := by
    have := (norm_le_pi_norm t j).trans ht
    rwa [Int.norm_eq_abs] at this
  have h : ((t j).natAbs : ℝ) ≤ Fintype.card β * 2 ^ S := by rw [Nat.cast_natAbs, Int.cast_abs]; exact derivation_kernel_bound
  exact_mod_cast h

private theorem nat_abs_coeff_le_coeff_l1_norm3 {τ : Type} (P : MvPolynomial τ ℤ) (s : τ →₀ ℕ) : (P.coeff s).natAbs ≤ coeffNatAbsSum5 P := by
  by_cases hs : s ∈ P.support
  · exact single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs
  · rw [notMem_support_iff.1 hs]
    exact Nat.zero_le _

private theorem twice_scaled_pow_le_succ_pow2 {g m n D : ℕ} (hg : 1 ≤ g) (hm : m ≤ g) (hn : n < m)
    (hD : D = 2 * g ^ g * (g * (g + 1)) ^ g) : 2 * (g ^ m * (m * ((g + 1) * D) + 1) ^ n) ≤ (D + 1) ^ m := by
  have hgg : 1 ≤ g * (g + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hB : m * ((g + 1) * D) + 1 ≤ g * (g + 1) * (D + 1) := by
    have := Nat.mul_le_mul_right ((g + 1) * D) hm
    nlinarith
  calc 2 * (g ^ m * (m * ((g + 1) * D) + 1) ^ n)
      ≤ 2 * (g ^ g * ((g * (g + 1)) ^ g * (D + 1) ^ n)) := by
        refine Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_right hg hm) ?_)
        calc (m * ((g + 1) * D) + 1) ^ n ≤ (g * (g + 1) * (D + 1)) ^ n := Nat.pow_le_pow_left hB n
          _ = (g * (g + 1)) ^ n * (D + 1) ^ n := mul_pow _ _ _
          _ ≤ (g * (g + 1)) ^ g * (D + 1) ^ n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hgg (by omega))
    _ = D * (D + 1) ^ n := by rw [hD]; ring
    _ ≤ (D + 1) ^ (n + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le ((D + 1) ^ n)]
    _ ≤ (D + 1) ^ m := Nat.pow_le_pow_right (by omega) hn

private theorem scaled_degree_le_growth_growth {G : ℕ → ℕ} (hG : Good G) {g D : ℕ} (hD : D = 2 * g ^ g * (g * (g + 1)) ^ g) :
    g * (g + 3) * D ≤ G (G g) := by
  have h1 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2 : (G g + 2) ^ (G g + 2) ≤ G (G g) := hG.2 (G g)
  have hpos : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  have h3 : g * (g + 3) * D ≤ ((g + 2) ^ (g + 2)) ^ 3 := by
    rw [hD]
    calc g * (g + 3) * (2 * g ^ g * (g * (g + 1)) ^ g) = (2 * g * (g + 3)) * g ^ g * (g * (g + 1)) ^ g := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ g * ((g + 2) ^ 2) ^ g := by
        refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) g)) (Nat.pow_le_pow_left ?_ g)
        · have : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
          nlinarith [Nat.zero_le (g ^ 3)]
        · nlinarith
      _ = (g + 2) ^ (3 * g + 3) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ (g + 2) ^ (3 * (g + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (g + 2)) ^ 3 := by rw [← pow_mul, mul_comm]
  calc g * (g + 3) * D ≤ ((g + 2) ^ (g + 2)) ^ 3 := h3
    _ ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := h2

private theorem growth_twice_le_iterate_99 {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have hle : ∀ b, b ≤ G b := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b))
  have : ∀ k, G^[2] g ≤ G^[2 + k] g := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (by rw [← add_assoc, Function.iterate_succ_apply']; exact hle _)
  exact this 97

theorem uniform_power_four_mass_gap : CountOfLift := by
  intro G G' hL E g ι _ z hF hlt
  classical
  obtain ⟨hτ, hι, hz⟩ := hF
  have hg : 1 ≤ g := by omega
  set m := Fintype.card ι with hm
  set n := Fintype.card E.τ with hn
  set D := 2 * g ^ g * (g * (g + 1)) ^ g with hD
  choose a f ha hf heq using fun l => exists_common_denominator_reductions E.indep (hz l) D
  set B := m * ((g + 1) * D) with hB
  set Q : (ι → Fin (D + 1)) → (ι → Fin g) → MvPolynomial E.τ ℤ := fun α β => ∏ l, f l (α l) (β l) with hQ
  have hDegBound2 : ∀ α β, (Q α β).totalDegree ≤ B := fun α β =>
    (totalDegree_finsetProd _ _).trans ((sum_le_sum fun l _ => (hf l _ _).1).trans (by simp [hB, hm]))
  have hQBound29 : ∀ α β, coeffNatAbsSum5 (Q α β) ≤ 2 ^ B := fun α β =>
    (coeff_l1_norm_prod_le _ _).trans ((prod_le_prod fun l _ => (hf l _ _).2).trans
      (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
  have hAux : ∀ α : ι → Fin (D + 1), (∏ l, aeval E.y (a l)) ^ D * ∏ l, z l ^ (α l : ℕ) =
      ∑ β : ι → Fin g, aeval E.y (Q α β) * ∏ l, z l ^ (β l : ℕ) := by
    intro α
    rw [← prod_pow, ← prod_mul_distrib,
      prod_congr rfl fun l _ => heq l (α l) (Nat.lt_succ_iff.1 (α l).2), prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun β _ => ?_
    rw [prod_mul_distrib, hQ, map_prod]
  set mono : (E.τ → Fin (B + 1)) → (E.τ →₀ ℕ) := fun γ => Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ)
    with hmono
  set M : Matrix ((ι → Fin g) × (E.τ → Fin (B + 1))) (ι → Fin (D + 1)) ℤ := fun r α => (Q α r.1).coeff (mono r.2)
    with hM
  have hrows : Fintype.card ((ι → Fin g) × (E.τ → Fin (B + 1))) = g ^ m * (B + 1) ^ n := by
    simp [Fintype.card_prod, hm, hn]
  have hcols : Fintype.card (ι → Fin (D + 1)) = (D + 1) ^ m := by simp [hm]
  have h2 := twice_scaled_pow_le_succ_pow2 hg hι hlt hD
  obtain ⟨t, hScalarCondition, htBound, htBound5⟩ := exists_small_nonzero_int_kernel_vector M B (fun r α => (nat_abs_coeff_le_coeff_l1_norm3 _ _).trans (hQBound29 _ _))
    (by rw [hrows]; positivity) (by rw [hrows, hcols]; exact h2)
  rw [hcols] at htBound5
  have hR : ∀ β, ∑ α, C (t α) * Q α β = 0 := by
    intro β
    ext s
    rw [coeff_sum]
    simp only [coeff_C_mul]
    show _ = (0 : ℤ)
    by_cases hs : ∀ i, s i ≤ B
    · set γ : E.τ → Fin (B + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      have hγ : mono γ = s := by ext i; simp [hmono, γ]
      have h := congrFun htBound (β, γ)
      simp only [Matrix.mulVec, dotProduct, hM, hγ, Pi.zero_apply] at h
      rw [← h]
      exact sum_congr rfl fun α _ => mul_comm _ _
    · obtain ⟨i, hi⟩ : ∃ i, B < s i := by simpa using hs
      refine sum_eq_zero fun α _ => ?_
      rw [coeff_eq_zero_of_totalDegree_lt ((hDegBound2 α β).trans_lt (hi.trans_le (exponent_le_sum s i))), mul_zero]
  set mono' : (ι → Fin (D + 1)) → (ι →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ) with hMonomialAux
  have hinj : Function.Injective mono' := by
    intro α α' h
    funext l
    exact Fin.ext (by simpa [hMonomialAux] using congrArg (fun s : ι →₀ ℕ => s l) h)
  set H : MvPolynomial ι ℤ := ∑ α, monomial (mono' α) (t α) with hH
  have homogeneousEvaluation : aeval z H = ∑ α, (t α : E.K) * ∏ l, z l ^ (α l : ℕ) := by
    rw [hH, map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    simp [hMonomialAux]
  have hNonneg : (∏ l, aeval E.y (a l)) ^ D ≠ 0 := pow_ne_zero _ (prod_ne_zero_iff.2 fun l _ => ha l)
  have hZeroTerm : aeval z H = 0 := by
    refine (mul_right_inj' hNonneg).1 ?_
    rw [mul_zero, homogeneousEvaluation, mul_sum]
    calc ∑ α, (∏ l, aeval E.y (a l)) ^ D * ((t α : E.K) * ∏ l, z l ^ (α l : ℕ))
        = ∑ α, (t α : E.K) * ∑ β : ι → Fin g, aeval E.y (Q α β) * ∏ l, z l ^ (β l : ℕ) :=
          sum_congr rfl fun α _ => by rw [← hAux α]; ring
      _ = ∑ β : ι → Fin g, aeval E.y (∑ α, C (t α) * Q α β) * ∏ l, z l ^ (β l : ℕ) := by
          simp only [mul_sum, map_sum, map_mul, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by rw [aeval_C, algebraMap_int_eq, eq_intCast]; ring
      _ = 0 := sum_eq_zero fun β _ => by rw [hR β, map_zero, zero_mul]
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.1 hScalarCondition
  have hHNonneg : H ≠ 0 := by
    intro h
    apply hα₀
    have hc : H.coeff (mono' α₀) = 0 := by rw [h]; rfl
    rw [hH, coeff_sum, sum_eq_single α₀ (fun α _ hα => by
      rw [coeff_monomial]; exact ite_eq_right_iff.2 fun e => absurd (hinj e) hα) (fun h => absurd (mem_univ _) h),
      coeff_monomial] at hc
    simpa using hc
  have hsize : g * (g + 3) * D ≤ G' g := (scaled_degree_le_growth_growth hL.1 hD).trans ((growth_twice_le_iterate_99 hL.1 g).trans (hL.2 g))
  have hIndexWeightEq : H.totalDegree ≤ G' g := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => (total_degree_monomial_le2 _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ l, mono' α l ≤ ∑ _l : ι, D := sum_le_sum fun l _ => by simpa [hMonomialAux] using Nat.lt_succ_iff.1 (α l).2
      _ = m * D := by simp [hm]
      _ ≤ g * (g + 3) * D := Nat.mul_le_mul_right D (by nlinarith)
      _ ≤ G' g := hsize
  have hLamBound2 : coeffNatAbsSum5 H ≤ 2 ^ G' g := by
    have hBoundD : (D + 1) ^ m ≤ 2 ^ (D * m) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) m
    calc coeffNatAbsSum5 H ≤ ∑ α, coeffNatAbsSum5 (monomial (mono' α) (t α)) := coeff_l1_norm_sum_le _ _
      _ = ∑ α, (t α).natAbs := sum_congr rfl fun α _ => coeff_l1_norm_monomial _ _
      _ ≤ ∑ _α : ι → Fin (D + 1), (D + 1) ^ m * 2 ^ B := sum_le_sum fun α _ => htBound5 α
      _ = (D + 1) ^ m * ((D + 1) ^ m * 2 ^ B) := by rw [sum_const, card_univ, hcols, smul_eq_mul]
      _ ≤ 2 ^ (D * m) * (2 ^ (D * m) * 2 ^ B) := Nat.mul_le_mul hBoundD (Nat.mul_le_mul_right _ hBoundD)
      _ = 2 ^ (m * D * (g + 3)) := by rw [← pow_add, ← pow_add, hB]; ring_nf
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right D hι)).trans (le_of_eq_of_le (by ring) hsize))
  exact ⟨H, hHNonneg, ⟨hIndexWeightEq, hLamBound2⟩, hZeroTerm⟩

end ArithmeticCore.V.Vojta.Size2
