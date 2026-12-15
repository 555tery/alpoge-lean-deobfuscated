/- Reading edition
Proves p^(4^(j−1)(4^(j−1)−1)/2) divides a determinant built from iterated duplication
forms when p ≥ 5 divides 4A³+27B², by shifting to a double root and tracking ideal powers.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults

open MvPolynomial

private theorem exists_double_root_mod_p (A B : ℤ) (p : ℕ) (hp : p.Prime) (hFifth : 5 ≤ p)
    (hpAux : (p : ℤ) ∣ shortDiscriminantFactor A B) :
    ∃ x₀ : ℤ, (p : ℤ) ∣ x₀ ^ 3 + A * x₀ + B ∧ (p : ℤ) ∣ 3 * x₀ ^ 2 + A := by
  have := Fact.mk hp
  have hD : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpAux
    rw [shortDiscriminantFactor] at this
    push_cast at this
    exact this
  have hUpper : ∀ m : ℕ, m < 5 → 0 < m → ((m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm hm0 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hm0 h
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hUpper 2 (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hUpper 3 (by norm_num) (by norm_num)
  suffices h : ∃ x : ZMod p, x ^ 3 + A * x + B = 0 ∧ 3 * x ^ 2 + A = 0 by
    obtain ⟨x, h1, h2⟩ := h
    obtain ⟨x₀, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨x₀, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
    · push_cast; exact h1
    · push_cast; exact h2
  by_cases hA : (A : ZMod p) = 0
  · have hB : (B : ZMod p) = 0 := by
      rw [hA] at hD
      have hPow27 : (27 : ZMod p) ≠ 0 := by
        have : (27 : ZMod p) = 3 ^ 3 := by norm_num
        rw [this]; exact pow_ne_zero 3 h3
      have hTwoLe : 27 * (B : ZMod p) ^ 2 = 0 := by simpa using hD
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hTwoLe).resolve_left hPow27)
    exact ⟨0, by simp [hB], by simp [hA]⟩
  · have hHalf3 : (2 * A : ZMod p) ≠ 0 := mul_ne_zero h2 hA
    refine ⟨-3 * B / (2 * A), ?_, ?_⟩
    · set x : ZMod p := -3 * B / (2 * A)
      have hx : 2 * A * x = -3 * B := by simp only [x]; field_simp
      have e : (2 * A : ZMod p) ^ 3 * (x ^ 3 + A * x + B) = 0 := by
        linear_combination ((2 * A * x) ^ 2 - 3 * B * (2 * A * x) + 9 * B ^ 2 + 4 * A ^ 3) * hx
          - B * hD
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 3 hHalf3)
    · set x : ZMod p := -3 * B / (2 * A)
      have hx : 2 * A * x = -3 * B := by simp only [x]; field_simp
      have e : (2 * A : ZMod p) ^ 2 * (3 * x ^ 2 + A) = 0 := by
        linear_combination 3 * (2 * A * x - 3 * B) * hx + hD
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hHalf3)

private def weightedPowerIdeal (q : ℤ) (m : ℕ) : Ideal (MvPolynomial (Fin 2) ℤ) where
  carrier := {G | ∀ s : Fin 2 →₀ ℕ, q ^ (m - s 0) ∣ G.coeff s}
  add_mem' := by
    intro F G hF hG s
    rw [show (F + G).coeff s = F.coeff s + G.coeff s by simp]
    exact dvd_add (hF s) (hG s)
  zero_mem' := by
    intro s
    simp
  smul_mem' := by
    intro H G hG s
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.dvd_sum fun x hx => ?_
    have hs : x.1 0 + x.2 0 = s 0 := by
      rw [← Finsupp.add_apply, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    exact Dvd.dvd.mul_left ((pow_dvd_pow q (by omega)).trans (hG x.2)) _

private theorem mem_weightedPowerIdeal {q : ℤ} {m : ℕ} {G : MvPolynomial (Fin 2) ℤ} :
    G ∈ weightedPowerIdeal q m ↔ ∀ s : Fin 2 →₀ ℕ, q ^ (m - s 0) ∣ G.coeff s :=
  Iff.rfl

private def shiftIdeal (q : ℤ) : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0, C q}

private theorem shiftIdeal_pow_le (q : ℤ) (m : ℕ) : shiftIdeal q ^ m ≤ weightedPowerIdeal q m := by
  induction m with
  | zero =>
    intro G _
    rw [mem_weightedPowerIdeal]
    intro s
    simp
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro r hr t ht
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp ht
    have hr' := mem_weightedPowerIdeal.mp (ih hr)
    have h1 : X 0 * r ∈ weightedPowerIdeal q (m + 1) := by
      rw [mem_weightedPowerIdeal]
      intro s
      classical
      rw [MvPolynomial.coeff_X_mul' s (0 : Fin 2) r]
      split_ifs with hs
      · have h0 : s 0 ≠ 0 := Finsupp.mem_support_iff.mp hs
        have := hr' (s - Finsupp.single 0 1)
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
        rwa [show m + 1 - s 0 = m - (s 0 - 1) by omega]
      · exact dvd_zero _
    have h2 : C q * r ∈ weightedPowerIdeal q (m + 1) := by
      rw [mem_weightedPowerIdeal]
      intro s
      rw [MvPolynomial.coeff_C_mul]
      refine (pow_dvd_pow q (by omega : m + 1 - s 0 ≤ m - s 0 + 1)).trans ?_
      rw [pow_succ']
      exact mul_dvd_mul_left q (hr' s)
    have e : r * (c * X 0 + d * C q) = c * (X 0 * r) + d * (C q * r) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

private theorem duplication_mem_of_quartic {R : Type} [CommRing R] (A B : ℤ) (u : Fin 2 → R) (M : AddSubgroup R)
    (hM : ∀ a b : ℕ, a + b = 4 → u 0 ^ a * u 1 ^ b ∈ M) (c : Fin 2) : duplicationForms A B u c ∈ M := by
  have hz : ∀ (z : ℤ) (a b : ℕ), a + b = 4 → (z : R) * (u 0 ^ a * u 1 ^ b) ∈ M := by
    intro z a b h
    rw [← zsmul_eq_mul]
    exact M.zsmul_mem (hM a b h) z
  fin_cases c
  · have e : duplicationForms A B u 0 = ((1 : ℤ) : R) * (u 0 ^ 4 * u 1 ^ 0)
        + ((-2 * A : ℤ) : R) * (u 0 ^ 2 * u 1 ^ 2) + ((-8 * B : ℤ) : R) * (u 0 ^ 1 * u 1 ^ 3)
        + ((A ^ 2 : ℤ) : R) * (u 0 ^ 0 * u 1 ^ 4) := by
      simp only [duplicationForms, Matrix.cons_val_zero]
      push_cast
      ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact M.add_mem (M.add_mem (M.add_mem (hz _ 4 0 rfl) (hz _ 2 2 rfl)) (hz _ 1 3 rfl))
      (hz _ 0 4 rfl)
  · have e : duplicationForms A B u 1 = ((4 : ℤ) : R) * (u 0 ^ 3 * u 1 ^ 1)
        + ((4 * A : ℤ) : R) * (u 0 ^ 1 * u 1 ^ 3) + ((4 * B : ℤ) : R) * (u 0 ^ 0 * u 1 ^ 4) := by
      simp only [duplicationForms, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact M.add_mem (M.add_mem (hz _ 3 1 rfl) (hz _ 1 3 rfl)) (hz _ 0 4 rfl)

private theorem map_duplication {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : ℤ)
    (u : Fin 2 → R) (c : Fin 2) : φ (duplicationForms A B u c) = duplicationForms A B (fun c => φ (u c)) c := by
  fin_cases c
  · simp [duplicationForms, map_ofNat φ 2, map_ofNat φ 8]
  · simp [duplicationForms, map_ofNat φ 4]

private def shiftedIterate (A B x₀ : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![X 0 + C x₀ * X 1, X 1]
  | i + 1 => duplicationForms A B (shiftedIterate A B x₀ i)

private theorem eval_shiftedIterate (A B x₀ : ℤ) (v : Fin 2 → ℤ) (i : ℕ) (c : Fin 2) :
    eval ![v 0 - x₀ * v 1, v 1] (shiftedIterate A B x₀ i c) = eval v (iteratedDuplicationForms A B i c) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simp [shiftedIterate, iteratedDuplicationForms]
  | succ i ih =>
    rw [shiftedIterate, iteratedDuplicationForms, map_duplication, map_duplication]
    congr 1
    funext c
    exact ih c

private theorem shiftedIterate_isHomogeneous (A B x₀ : ℤ) (i : ℕ) (c : Fin 2) :
    (shiftedIterate A B x₀ i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero =>
    fin_cases c
    · simpa [shiftedIterate] using (isHomogeneous_X ℤ (0 : Fin 2)).add (isHomogeneous_C_mul_X x₀ 1)
    · simpa [shiftedIterate] using isHomogeneous_X ℤ (1 : Fin 2)
  | succ i ih =>
    rw [shiftedIterate, ← mem_homogeneousSubmodule, ← Submodule.mem_toAddSubgroup]
    refine duplication_mem_of_quartic A B _ _ (fun a b hab => ?_) c
    rw [Submodule.mem_toAddSubgroup, mem_homogeneousSubmodule]
    have h := ((ih 0).pow a).mul ((ih 1).pow b)
    rwa [← mul_add, hab, ← pow_succ] at h

private theorem shiftedIterate_one_mem (A B x₀ q : ℤ) (hf : q ∣ x₀ ^ 3 + A * x₀ + B)
    (hd : q ∣ 3 * x₀ ^ 2 + A) (c : Fin 2) : shiftedIterate A B x₀ 1 c ∈ shiftIdeal q := by
  obtain ⟨α, hα⟩ := hf
  obtain ⟨β, hβ⟩ := hd
  have hα' := congrArg (Int.cast : ℤ → MvPolynomial (Fin 2) ℤ) hα
  have hβ' := congrArg (Int.cast : ℤ → MvPolynomial (Fin 2) ℤ) hβ
  push_cast at hα' hβ'
  have hY : (X 0 : MvPolynomial (Fin 2) ℤ) ∈ shiftIdeal q := Ideal.subset_span (by simp)
  have hq : ((q : ℤ) : MvPolynomial (Fin 2) ℤ) ∈ shiftIdeal q := by
    rw [← eq_intCast C q]
    exact Ideal.subset_span (by simp)
  have hC : (C x₀ : MvPolynomial (Fin 2) ℤ) = (x₀ : MvPolynomial (Fin 2) ℤ) := eq_intCast C x₀
  set Y : MvPolynomial (Fin 2) ℤ := X 0
  set Z : MvPolynomial (Fin 2) ℤ := X 1
  have hF : (Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3 ∈ shiftIdeal q := by
    have e : (Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3
        = Y * (Y ^ 2 + 3 * x₀ * Y * Z)
          + (q : MvPolynomial (Fin 2) ℤ) * (β * Y * Z ^ 2 + α * Z ^ 3) := by
      linear_combination Z ^ 3 * hα' + Y * Z ^ 2 * hβ'
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hY) (Ideal.mul_mem_right _ _ hq)
  have hG : 3 * (Y + x₀ * Z) ^ 2 + A * Z ^ 2 ∈ shiftIdeal q := by
    have e : 3 * (Y + x₀ * Z) ^ 2 + A * Z ^ 2
        = Y * (3 * Y + 6 * x₀ * Z) + (q : MvPolynomial (Fin 2) ℤ) * (β * Z ^ 2) := by
      linear_combination Z ^ 2 * hβ'
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hY) (Ideal.mul_mem_right _ _ hq)
  fin_cases c
  · have e : shiftedIterate A B x₀ 1 0 = (3 * (Y + x₀ * Z) ^ 2 + A * Z ^ 2) ^ 2
        - 8 * (Y + x₀ * Z) * ((Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3) := by
      simp only [shiftedIterate, duplicationForms, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hC]
      ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ hG 2 (by norm_num)) (Ideal.mul_mem_left _ _ hF)
  · have e : shiftedIterate A B x₀ 1 1
        = 4 * Z * ((Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3) := by
      simp only [shiftedIterate, duplicationForms, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hC]
      ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact Ideal.mul_mem_left _ _ hF

private theorem shiftedIterate_mem_pow (A B x₀ q : ℤ) (hf : q ∣ x₀ ^ 3 + A * x₀ + B)
    (hd : q ∣ 3 * x₀ ^ 2 + A) (i : ℕ) (c : Fin 2) :
    shiftedIterate A B x₀ (i + 1) c ∈ shiftIdeal q ^ 4 ^ i := by
  induction i generalizing c with
  | zero => simpa using shiftedIterate_one_mem A B x₀ q hf hd c
  | succ i ih =>
    rw [shiftedIterate, ← Submodule.mem_toAddSubgroup]
    refine duplication_mem_of_quartic A B _ _ (fun a b hab => ?_) c
    rw [Submodule.mem_toAddSubgroup]
    have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (ih 0) a) (Ideal.pow_mem_pow (ih 1) b)
    rwa [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, hab, ← pow_succ] at h

private def shiftedIterateMonomial (A B x₀ : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, shiftedIterate A B x₀ i 0 ^ (a i : ℕ) * shiftedIterate A B x₀ i 1 ^ (3 - (a i : ℕ))

private theorem eval_shearForm (A B x₀ : ℤ) (j : ℕ) (a : Fin j → Fin 4) (v : Fin 2 → ℤ) :
    eval ![v 0 - x₀ * v 1, v 1] (shiftedIterateMonomial A B x₀ j a) = eval v (duplicationMonomialProduct A B j a) := by
  simp [shiftedIterateMonomial, duplicationMonomialProduct, map_prod, eval_shiftedIterate]

private theorem sum_three_mul_four_pow (j : ℕ) : ∑ i ∈ Finset.range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega

private theorem shifted_iterate_monomial_is_homogeneous (A B x₀ : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (shiftedIterateMonomial A B x₀ j a).IsHomogeneous (4 ^ j - 1) := by
  have h := IsHomogeneous.prod Finset.univ
    (fun i : Fin j => shiftedIterate A B x₀ i 0 ^ (a i : ℕ) * shiftedIterate A B x₀ i 1 ^ (3 - (a i : ℕ)))
    (fun i : Fin j => 3 * 4 ^ (i : ℕ)) (fun i _ => ?_)
  · rwa [Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i), sum_three_mul_four_pow] at h
  · have hi := ((shiftedIterate_isHomogeneous A B x₀ i 0).pow (a i : ℕ)).mul
      ((shiftedIterate_isHomogeneous A B x₀ i 1).pow (3 - (a i : ℕ)))
    have ha : (a i : ℕ) ≤ 3 := by omega
    rwa [← mul_add, Nat.add_sub_cancel' ha, Nat.mul_comm (4 ^ (i : ℕ)) 3] at hi

private theorem shearForm_mem_pow (A B x₀ q : ℤ) (hf : q ∣ x₀ ^ 3 + A * x₀ + B)
    (hd : q ∣ 3 * x₀ ^ 2 + A) (j : ℕ) (hj : 1 ≤ j) (a : Fin j → Fin 4) :
    shiftedIterateMonomial A B x₀ j a ∈ shiftIdeal q ^ (4 ^ (j - 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [shiftedIterateMonomial, Fin.prod_univ_succ, Nat.add_sub_cancel, ← sum_three_mul_four_pow,
    ← Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i), ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ => ?_)
  have ha : (a i.succ : ℕ) ≤ 3 := by omega
  have h := Ideal.mul_mem_mul
    (Ideal.pow_mem_pow (shiftedIterate_mem_pow A B x₀ q hf hd i 0) (a i.succ : ℕ))
    (Ideal.pow_mem_pow (shiftedIterate_mem_pow A B x₀ q hf hd i 1) (3 - (a i.succ : ℕ)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' ha, mul_comm] at h
  simpa [Fin.val_succ] using h

private def binaryExponent2 (d t : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 t + Finsupp.single 1 (d - t)

private theorem binaryExponent_zero (d t : ℕ) : binaryExponent2 d t 0 = t := by
  simp [binaryExponent2]

private theorem eval_homogeneous_binary {G : MvPolynomial (Fin 2) ℤ} {d : ℕ}
    (hG : G.IsHomogeneous d) (w : Fin 2 → ℤ) :
    eval w G = ∑ t ∈ Finset.range (d + 1),
      G.coeff (binaryExponent2 d t) * (w 0 ^ t * w 1 ^ (d - t)) := by
  rw [eval_eq']
  have hsub : G.support ⊆ (Finset.range (d + 1)).image (binaryExponent2 d) := by
    intro s hs
    have hdeg : s.degree = d := by
      by_contra h
      exact (mem_support_iff.mp hs) (hG.coeff_eq_zero h)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    refine Finset.mem_image.mpr ⟨s 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext i
    fin_cases i
    · simp [binaryExponent2]
    · simp [binaryExponent2]
      omega
  rw [Finset.sum_subset hsub (fun s _ hs => by rw [notMem_support_iff.mp hs, zero_mul]),
    Finset.sum_image (fun t _ t' _ h => by
      simpa [binaryExponent_zero] using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [binaryExponent2, Fin.prod_univ_two]

private theorem prod_dvd_det_of_col_dvd {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (e : ι → ℤ) (h : ∀ a c, e c ∣ M a c) : (∏ c, e c) ∣ M.det := by
  have h' : ∀ a c, ∃ r, M a c = e c * r := h
  choose N hN using h'
  have hM : M = Matrix.of fun a c => e c * Matrix.of N a c := by
    ext a c
    exact hN a c
  rw [hM, Matrix.det_mul_row]
  exact dvd_mul_right _ _

private theorem sum_range_sub_eq (n k : ℕ) (h : n ≤ k) :
    ∑ t ∈ Finset.range k, (n - 1 - t) = n * (n - 1) / 2 := by
  induction k, h using Nat.le_induction with
  | base => rw [← Finset.sum_range_id]; exact Finset.sum_range_reflect (fun t => t) n
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih]
    omega

theorem prime_pow_dvd_det : BadPrimeDeterminantDivisibility := by
  intro A B _ p hp hFifth hpAux j hj v
  obtain ⟨x₀, hf, hd⟩ := exists_double_root_mod_p A B p hp hFifth hpAux
  have hnk : 4 ^ (j - 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
  have hk : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
  let e : (Fin j → Fin 4) ≃ Fin (4 ^ j) := Fintype.equivFinOfCardEq hcard
  let w : (Fin j → Fin 4) → Fin 2 → ℤ := fun b => ![v b 0 - x₀ * v b 1, v b 1]
  let leftMatrix : Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ := Matrix.of fun a c =>
    (shiftedIterateMonomial A B x₀ j a).coeff (binaryExponent2 (4 ^ j - 1) (e c))
  let rightMatrix : Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ := Matrix.of fun c b =>
    w b 0 ^ (e c : ℕ) * w b 1 ^ (4 ^ j - 1 - (e c : ℕ))
  have hM : duplicationEvaluationMatrix A B j v = leftMatrix * rightMatrix := by
    ext a b
    simp only [duplicationEvaluationMatrix, Matrix.of_apply, Matrix.mul_apply, leftMatrix, rightMatrix]
    rw [← eval_shearForm A B x₀ j a (v b),
      eval_homogeneous_binary (shifted_iterate_monomial_is_homogeneous A B x₀ j a),
      Nat.sub_add_cancel hk, Finset.sum_range]
    refine (Equiv.sum_comp e (fun t : Fin (4 ^ j) =>
      (shiftedIterateMonomial A B x₀ j a).coeff (binaryExponent2 (4 ^ j - 1) t) *
        (w b 0 ^ (t : ℕ) * w b 1 ^ (4 ^ j - 1 - (t : ℕ))))).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [w]
  rw [hM, Matrix.det_mul]
  refine Dvd.dvd.mul_right ?_ _
  have hcol : ∀ a c, (p : ℤ) ^ (4 ^ (j - 1) - 1 - (e c : ℕ)) ∣ leftMatrix a c := by
    intro a c
    have := mem_weightedPowerIdeal.mp
      (shiftIdeal_pow_le _ _ (shearForm_mem_pow A B x₀ p hf hd j hj a))
      (binaryExponent2 (4 ^ j - 1) (e c))
    rwa [binaryExponent_zero] at this
  have h := prod_dvd_det_of_col_dvd leftMatrix _ hcol
  rwa [Finset.prod_pow_eq_pow_sum,
    Equiv.sum_comp e (fun t : Fin (4 ^ j) => 4 ^ (j - 1) - 1 - (t : ℕ)),
    Fin.sum_univ_eq_sum_range (fun t => 4 ^ (j - 1) - 1 - t),
    sum_range_sub_eq _ _ hnk] at h

end ArithmeticResults
