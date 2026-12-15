/- Reading edition
Combines valuation estimates for coordinate ratios, derivatives and symbols to establish
the box integrality lower bound 98n − 14 max(7e − a, 0).
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace box_integrality

def HasOrderAtLeast2 (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ secondaryOrder γ

theorem valuation_order_coe5 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [secondaryOrder]

theorem valuation_order_mul31 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_order_coe5, valuation_order_coe5, valuation_order_coe5, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem valuation_order_one5 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_order_coe5]; simp

theorem valuation_order_inv2 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  have h := valuation_order_mul31 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, valuation_order_one5] at h; linarith

theorem valuation_order_div3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  rw [div_eq_mul_inv, valuation_order_mul31 hx (inv_ne_zero hy), valuation_order_inv2 hy]; ring

theorem valuation_order_pow17 {x : Γ} (hx : x ≠ 0) (k : ℕ) : secondaryOrder (x ^ k) = k * secondaryOrder x := by
  induction k with
  | zero => simp [valuation_order_one5]
  | succ k ih => rw [pow_succ, valuation_order_mul31 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem valuation_order_antitone_of_dim_eq {x y : Γ} (hx : x ≠ 0) (hl : size2 x = size2 y) (h : x ≤ y) :
    secondaryOrder y ≤ secondaryOrder x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [valuation_order_coe5, valuation_order_coe5]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [size2] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem HasOrderAtLeast2.mul {b c : ℤ} {x y : Γ} (hx : HasOrderAtLeast2 b x) (hy : HasOrderAtLeast2 c y) :
    HasOrderAtLeast2 (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [valuation_order_mul31 h0 h1]; omega

theorem HasOrderAtLeast2.pow {b : ℤ} {x : Γ} (hx : HasOrderAtLeast2 b x) (k : ℕ) : HasOrderAtLeast2 (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [valuation_order_one5]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [valuation_order_pow17 h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem HasOrderAtLeast2.div_of_order_le {b c : ℤ} {x y : Γ} (hx : HasOrderAtLeast2 b x) (hy : y ≠ 0) (hc : secondaryOrder y ≤ c) :
    HasOrderAtLeast2 (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [valuation_order_div3 h0 hy]; omega

theorem HasOrderAtLeast2.max {b : ℤ} {x y : Γ} (hx : HasOrderAtLeast2 b x) (hy : HasOrderAtLeast2 b y) :
    HasOrderAtLeast2 b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem HasOrderAtLeast2.mono {b c : ℤ} {x : Γ} (hx : HasOrderAtLeast2 b x) (h : c ≤ b) : HasOrderAtLeast2 c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem HasOrderAtLeast2.finset_sup5 {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, HasOrderAtLeast2 b (f i)) :
    HasOrderAtLeast2 b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem HasOrderAtLeast2.of_le_of_dim_eq {b : ℤ} {x y : Γ} (hl : size2 x = size2 y) (h : x ≤ y) (hy :
    HasOrderAtLeast2 b y) : HasOrderAtLeast2 b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := valuation_order_antitone_of_dim_eq hx hl h; omega

theorem dim_one21 : size2 (1 : Γ) = 0 := by
  unfold size2; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem HasOrderAtLeast2.add (hWitness : ∀ g, size2 (v g) = 0) {b : ℤ} {x y : F} (hx : HasOrderAtLeast2 b (v x))
    (hy : HasOrderAtLeast2 b (v y)) :
    HasOrderAtLeast2 b (v (x + y)) := by
  have hm : size2 (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, hWitness]
  exact HasOrderAtLeast2.of_le_of_dim_eq (by rw [hWitness, hm]) (v.map_add x y) (HasOrderAtLeast2.max hx hy)

theorem HasOrderAtLeast2.valuation_neg2 {b : ℤ} {x : F} (hx : HasOrderAtLeast2 b (v x)) : HasOrderAtLeast2 b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem HasOrderAtLeast2.sub2 (hWitness : ∀ g, size2 (v g) = 0) {b : ℤ} {x y : F} (hx : HasOrderAtLeast2 b (v x))
    (hy : HasOrderAtLeast2 b (v y)) :
    HasOrderAtLeast2 b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact HasOrderAtLeast2.add v hWitness hx (HasOrderAtLeast2.valuation_neg2 v hy)

theorem HasOrderAtLeast2.self (x : Γ) : HasOrderAtLeast2 (secondaryOrder x) x := Or.inr le_rfl

theorem valuation_order_nonneg_of_le_one (hWitness : ∀ g, size2 (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) :
    0 ≤ secondaryOrder (v x) := by
  have := valuation_order_antitone_of_dim_eq ((v.ne_zero_iff).mpr hx) (by rw [hWitness, dim_one21]) h
  rw [valuation_order_one5] at this; exact this

theorem valuation_order_map_mul4 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (v (x * y)) =
    secondaryOrder (v x) + secondaryOrder (v y) := by
  rw [v.map_mul, valuation_order_mul31 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem valuation_order_map_div2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (v (x / y)) =
    secondaryOrder (v x) - secondaryOrder (v y) := by
  rw [v.map_div, valuation_order_div3 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem log_derivative_order_bound (hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → n ≤ secondaryOrder (v (D g))) ∧
    n - e ≤ secondaryOrder (v (D g)) - secondaryOrder (v g)) {x : F} (hx : x ≠ 0) :
    HasOrderAtLeast2 (n - min e (max (secondaryOrder (v x)) (-secondaryOrder (v x)))) (v (logDeriv2 D x)) := by
  by_cases h0 : D x = 0; · left; simp [logDeriv2, h0]
  right
  have hom : secondaryOrder (v (logDeriv2 D x)) = secondaryOrder (v (D x)) - secondaryOrder (v x) := valuation_order_map_div2 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (secondaryOrder (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hNondeg4 : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have hInvAux8 : D x⁻¹ ≠ 0 := by rw [hNondeg4]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have hNormLe : secondaryOrder (v x⁻¹) = -secondaryOrder (v x) := by
      rw [v.map_inv, valuation_order_inv2 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ hInvAux8).1 (by omega)
    rw [hNondeg4, Valuation.map_neg, v.map_div, v.map_pow,
      valuation_order_div3 ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      valuation_order_pow17 ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def orderAdjustedBound (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem delta_ratio_order_nonneg (hWitness : ∀ g, size2 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    HasOrderAtLeast2 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [valuation_order_map_div2 v h0 hg]
  have := valuation_order_antitone_of_dim_eq ((v.ne_zero_iff).mpr h0) (by rw [hWitness, hWitness]) (hδ g); omega

theorem half_symbol_order_bound (hWitness : ∀ g, size2 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → n ≤ secondaryOrder (v (D g))) ∧
        n - e ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (h2 : (2 : F) ≠ 0) (hTwoVal : secondaryOrder (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    HasOrderAtLeast2 (min (orderAdjustedBound n e (secondaryOrder (v g))) (orderAdjustedBound n e (secondaryOrder (v h))))
        (v (halfSymbol D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g := by
    simp only [symbol, logDeriv2]; field_simp
  have a1 : HasOrderAtLeast2 (orderAdjustedBound n e (secondaryOrder (v h))) (v (δ g / g * logDeriv2 D h)) := by
    rw [v.map_mul]; simpa [orderAdjustedBound] using HasOrderAtLeast2.mul (delta_ratio_order_nonneg v δ hWitness hδ hg)
        (log_derivative_order_bound v D n e hD hh)
  have a2 : HasOrderAtLeast2 (orderAdjustedBound n e (secondaryOrder (v g))) (v (δ h / h * logDeriv2 D g)) := by
    rw [v.map_mul]; simpa [orderAdjustedBound] using HasOrderAtLeast2.mul (delta_ratio_order_nonneg v δ hWitness hδ hh)
        (log_derivative_order_bound v D n e hD hg)
  have a3 := HasOrderAtLeast2.sub2 v hWitness (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := HasOrderAtLeast2.div_of_order_le a3 ((v.ne_zero_iff).mpr h2) (le_of_eq hTwoVal)
  rw [← v.map_div] at this; simpa [halfSymbol] using this

end J

section M
variable {F : Type} [Field F]

theorem get_mem_bounded_products (L : List F) (p : Fin L.length) : L.get p ∈ boundedLaurentProducts 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem one_mem_bounded_products (L : List F) : (1 : F) ∈ boundedLaurentProducts 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem get_div_get_mem_bounded_products2 (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ boundedLaurentProducts 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem mem_bounded_products_of_mem {L : List F} {x : F} (hx : x ∈ L) : x ∈ boundedLaurentProducts 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact get_mem_bounded_products L p

theorem div_mem_bounded_products_of_mem {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ boundedLaurentProducts 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact one_mem_bounded_products L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact get_div_get_mem_bounded_products2 L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem coord_mem_cone_generators3 (i : Fin 4) : u i ∈ comparisonList D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem pair_sum_mem_cone_generators2 (i j : Fin 4) : u i + u j ∈ comparisonList D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem log_deriv_ratio_mem_cone_generators (i j : Fin 4) : logDeriv2 D (u i / u j) ∈ comparisonList D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem rank_index_mem_cone_generators (i j k : Fin 4) : halfSymbol D δ (u i / u k) (u j / u k) ∈ comparisonList D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem scaled_symbol_mem_cone_generators (i : Fin 3) : scaledPairSumHalfSymbol D δ (permutePairing i u) ∈ comparisonList D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure Good (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  hWitness : ∀ g, size2 (v g) = 0
  presentedSubmodule : NondegenerateSolution D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → n ≤ secondaryOrder (v (D g))) ∧ n - e ≤ secondaryOrder (v (D g)) - secondaryOrder (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  hTwoVal : secondaryOrder (v 2) = 0
  t1 : ∀ i, secondaryOrder (w (u i)) = secondaryOrder (v (u i))
  t2 : ∀ i j, secondaryOrder (w (u i + u j)) = secondaryOrder (v (u i + u j))
  hEstimate13 : ∀ i j, secondaryOrder (w (logDeriv2 D (u i / u j))) = secondaryOrder (v (logDeriv2 D (u i / u j)))
  zilber_pink_of_orthogonal_to_both : ∀ i j k, secondaryOrder (w (halfSymbol D δ (u i / u k) (u j / u k))) =
      secondaryOrder (v (halfSymbol D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  scaled_C_zero_add_beta_le_C_zero_aux : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : secondaryOrder (n746359 w u) = m0
  ord : ∀ i, secondaryOrder (v (u i)) - m0 = 0 ∨ a ≤ secondaryOrder (v (u i)) - m0

theorem coordinate_sup_comp_perm2 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem matched_basic_comp_perm6 {D : Derivation K F F} {u : Fin 4 → F} (h : NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem Good.comp_perm2 {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : Good v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    Good v w D δ n e a m0 (u ∘ σ) where
  hWitness := h.hWitness
  presentedSubmodule := matched_basic_comp_perm6 h.presentedSubmodule σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  hTwoVal := h.hTwoVal
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  hEstimate13 i j := h.hEstimate13 (σ i) (σ j)
  zilber_pink_of_orthogonal_to_both i j k := h.zilber_pink_of_orthogonal_to_both (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  scaled_C_zero_add_beta_le_C_zero_aux i j k := h.scaled_C_zero_add_beta_le_C_zero_aux (σ i) (σ j) (σ k)
  hnA := by rw [coordinate_sup_comp_perm2]; exact h.hnA
  ord i := h.ord (σ i)

theorem HasOrderAtLeast2.translateWitt {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : secondaryOrder (w x) =
    secondaryOrder (v x)) (h : HasOrderAtLeast2 b (v x)) :
    HasOrderAtLeast2 b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem Good.coordinate_sup_ne_zero2 (h : Good v w D δ n e a m0 u) : n746359 w u ≠ 0 := by
  have : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.presentedSubmodule.ne 0))) this)

theorem Good.exists_coord_order_eq_min (h : Good v w D δ n e a m0 u) : ∃ j, secondaryOrder (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold ValuationComplexes.n746359; rw [hj]

theorem Good.coord_order_sub_min_nonneg (h : Good v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ secondaryOrder (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem Good.min_order_le_order_add3 (h : Good v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (secondaryOrder (v x)) (secondaryOrder (v y)) ≤ secondaryOrder (v (x + y)) := by
  have := HasOrderAtLeast2.add v h.hWitness ((HasOrderAtLeast2.self (v x)).mono (min_le_left _ _))
    ((HasOrderAtLeast2.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem Good.min_order_le_pair_sum_order (h : Good v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (secondaryOrder (v (u i))) (secondaryOrder (v (u j))) ≤ secondaryOrder (v (u i + u j)) :=
  h.min_order_le_order_add3 (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne j) (h.presentedSubmodule.off i j hij)

theorem Good.min_pair_sum_order_coord_order_le (h : Good v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (secondaryOrder (v (u i + u j))) (secondaryOrder (v (u j))) ≤ secondaryOrder (v (u i)) := by
  have := h.min_order_le_order_add3 (h.presentedSubmodule.off i j hij) (neg_ne_zero.mpr (h.presentedSubmodule.ne j))
      (by simpa using h.presentedSubmodule.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem Good.pair_sum_eq_neg_complement (h : Good v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.presentedSubmodule.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem Good.not_all_three_order_excess_pos (h : Good v w D δ n e a m0 u) :
    ¬ (0 < secondaryOrder (v (u 0)) - m0 ∧ 0 < secondaryOrder (v (u 1)) - m0 ∧ 0 < secondaryOrder (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.presentedSubmodule.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < secondaryOrder (v (u i)) - m0 → HasOrderAtLeast2 (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := HasOrderAtLeast2.valuation_neg2 v (HasOrderAtLeast2.add v h.hWitness (HasOrderAtLeast2.add v h.hWitness (l 0 h0)
      (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.presentedSubmodule.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.exists_coord_order_eq_min
  have := h.coord_order_sub_min_nonneg 0; have := h.coord_order_sub_min_nonneg 1; have :=
      h.coord_order_sub_min_nonneg 2; have := h.coord_order_sub_min_nonneg 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem Good.coordinate_sup_pow_order_le (h : Good v w D δ n e a m0 u) (k : ℕ) : secondaryOrder (n746359 w u ^ k) ≤ k * m0 := by
  rw [valuation_order_pow17 h.coordinate_sup_ne_zero2, h.hnA]

theorem Good.coordinate_order_bound2 (h : Good v w D δ n e a m0 u) (i : Fin 4) : HasOrderAtLeast2 (secondaryOrder
    (v (u i))) (w (u i)) := by
  have := HasOrderAtLeast2.self (w (u i)); rwa [h.t1] at this

theorem Good.ratio_log_derivative_order_bound (h : Good v w D δ n e a m0 u) (i j : Fin 4) :
    HasOrderAtLeast2 (orderAdjustedBound n e (secondaryOrder (v (u i)) - secondaryOrder (v (u j)))) (w (logDeriv2 D (u i / u j))) := by
  refine HasOrderAtLeast2.translateWitt (h.hEstimate13 i j) ?_
  have := log_derivative_order_bound v D n e h.hD (div_ne_zero (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne j))
  rwa [valuation_order_map_div2 v (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne j)] at this

theorem Good.pp (h : Good v w D δ n e a m0 u) (i j : Fin 4) :
    HasOrderAtLeast2 (7 * n + min (a - 7 * e) 0) (DiophantineExamples.pp D w u i j) := by
  unfold DiophantineExamples.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (HasOrderAtLeast2.div_of_order_le (((h.coordinate_order_bound2 i).mul (h.coordinate_order_bound2 j)).mul
      ((h.ratio_log_derivative_order_bound i j).pow 7)) (pow_ne_zero 2 h.coordinate_sup_ne_zero2)
    (h.coordinate_sup_pow_order_le 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [orderAdjustedBound]; push_cast; omega

theorem Good.f670928 (h : Good v w D δ n e a m0 u) : HasOrderAtLeast2 (7 * n + min (a - 7 * e) 0) (DiophantineExamples.f670928 D w u) :=
  HasOrderAtLeast2.finset_sup5 fun c => h.pp c.1 c.2

theorem Good.o153732 (h : Good v w D δ n e a m0 u) : HasOrderAtLeast2 (7 * n + min (a - 7 * e) 0) (DiophantineExamples.o153732 D w u) :=
  HasOrderAtLeast2.max (h.pp 0 1) (h.pp 2 3)

theorem Good.pair_sup_ne_zero (h : Good v w D δ n e a m0 u) : DiophantineExamples.f670928 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.presentedSubmodule.exists_nondegenerate_index
  have hp : DiophantineExamples.pp D w u i j ≠ 0 := by
    unfold DiophantineExamples.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.coordinate_sup_ne_zero2)
    exact mul_ne_zero (mul_ne_zero (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne j))))
  have : DiophantineExamples.pp D w u i j ≤ DiophantineExamples.f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem Good.coordinate_product_order_bound (h : Good v w D δ n e a m0 u) :
    HasOrderAtLeast2 (secondaryOrder (v (u 0)) + secondaryOrder (v (u 1)) + secondaryOrder (v (u 2)) +
        secondaryOrder (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.coordinate_order_bound2 0).mul (h.coordinate_order_bound2 1)).mul (h.coordinate_order_bound2 2)).mul
      (h.coordinate_order_bound2 3)

theorem Good.ratio_half_symbol_order_bound (h : Good v w D δ n e a m0 u) (i j k : Fin 4) :
    HasOrderAtLeast2 (min (orderAdjustedBound n e (secondaryOrder (v (u i)) - secondaryOrder (v (u k))))
        (orderAdjustedBound n e (secondaryOrder (v (u j)) - secondaryOrder (v (u k)))))
      (w (halfSymbol D δ (u i / u k) (u j / u k))) := by
  refine HasOrderAtLeast2.translateWitt (h.zilber_pink_of_orthogonal_to_both i j k) ?_
  have := half_symbol_order_bound v D δ n e h.hWitness h.hδ h.hD h.h2 h.hTwoVal (div_ne_zero (h.presentedSubmodule.ne i)
      (h.presentedSubmodule.ne k))
    (div_ne_zero (h.presentedSubmodule.ne j) (h.presentedSubmodule.ne k))
  rwa [valuation_order_map_div2 v (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne k),
      valuation_order_map_div2 v (h.presentedSubmodule.ne j) (h.presentedSubmodule.ne k)] at this

theorem Good.normalizedRankWeight (h : Good v w D δ n e a m0 u) :
    HasOrderAtLeast2 (7 * n + min (a - 7 * e) 0) (DiophantineExamples.normalizedRankWeight D w δ u) := by
  unfold DiophantineExamples.normalizedRankWeight
  rw [w.map_mul, w.map_pow]
  refine (HasOrderAtLeast2.div_of_order_le (h.coordinate_product_order_bound.mul ((h.ratio_half_symbol_order_bound
      1 2 3).pow 7)) (pow_ne_zero 4 h.coordinate_sup_ne_zero2) (h.coordinate_sup_pow_order_le 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.coord_order_sub_min_nonneg 0; have := h.coord_order_sub_min_nonneg 1; have :=
      h.coord_order_sub_min_nonneg 2; have := h.coord_order_sub_min_nonneg 3
  simp only [orderAdjustedBound]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem Good.order_max_eq_min_coordinate_order (h : Good v w D δ n e a m0 u) (i j : Fin 4) :
    secondaryOrder (Max.max (w (u i)) (w (u j))) = min (secondaryOrder (v (u i))) (secondaryOrder (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → secondaryOrder (v (u j)) ≤ secondaryOrder (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.presentedSubmodule.ne j)))]; exact hle
    have := valuation_order_nonneg_of_le_one v h.hWitness (div_ne_zero (h.presentedSubmodule.ne i)
        (h.presentedSubmodule.ne j)) (h.x1 i j h1)
    rw [valuation_order_map_div2 v (h.presentedSubmodule.ne i) (h.presentedSubmodule.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem Good.pairMaxRatio (h : Good v w D δ n e a m0 u) : pairMaxRatio w u ≠ 0 ∧ 0 ≤ secondaryOrder (pairMaxRatio w u) ∧
    secondaryOrder (pairMaxRatio w u) ≤ secondaryOrder (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.presentedSubmodule.ne _)
  have s1 := h.min_order_le_pair_sum_order (i := 0) (j := 1) (by decide)
  have s2 := h.min_order_le_pair_sum_order (i := 2) (j := 3) (by decide)
  have hPP23Eq : secondaryOrder (v (u 0 + u 1)) = secondaryOrder (v (u 2 + u 3)) := by rw [h.pair_sum_eq_neg_complement,
      Valuation.map_neg]
  have := h.coord_order_sub_min_nonneg 0; have := h.coord_order_sub_min_nonneg 1; have :=
      h.coord_order_sub_min_nonneg 2; have := h.coord_order_sub_min_nonneg 3
  unfold ValuationComplexes.pairMaxRatio
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.coordinate_sup_ne_zero2, ?_⟩
    rw [valuation_order_div3 (hm 0 1) h.coordinate_sup_ne_zero2, h.order_max_eq_min_coordinate_order, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.coordinate_sup_ne_zero2, ?_⟩
    rw [valuation_order_div3 (hm 2 3) h.coordinate_sup_ne_zero2, h.order_max_eq_min_coordinate_order, h.hnA]; omega

theorem Good.scaled_pair_sum_symbol_order_bound (h : Good v w D δ n e a m0 u) (hN : LocalConfiguration D w u)
    (hj : secondaryOrder (w (scaledPairSumHalfSymbol D δ u)) = secondaryOrder (v (scaledPairSumHalfSymbol D δ u))) :
    HasOrderAtLeast2 (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7) * n746359 w u ^ 3) := by
  have hPair2 : u 0 + u 1 ≠ 0 := h.presentedSubmodule.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → secondaryOrder (v (u k)) ≤ secondaryOrder (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.presentedSubmodule.ne k)))]
      exact le_of_lt hk
    have := valuation_order_nonneg_of_le_one v h.hWitness (div_ne_zero hPair2 (h.presentedSubmodule.ne k))
        (h.scaled_C_zero_add_beta_le_C_zero_aux 0 1 k h1)
    rw [valuation_order_map_div2 v hPair2 (h.presentedSubmodule.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have finiteness_branch_of_auxiliary_results := cr 3 hN.2.2
  have hjNe : HasOrderAtLeast2 (secondaryOrder (v (u 0 + u 1)) + min (orderAdjustedBound n e (secondaryOrder
      (v (u 1)) - secondaryOrder (v (u 3))))
      (orderAdjustedBound n e (secondaryOrder (v (u 0 + u 1)) - secondaryOrder (v (u 3)))) - (secondaryOrder
          (v (u 1)) + secondaryOrder (v (u 3))))
      (v (scaledPairSumHalfSymbol D δ u)) := by
    have := half_symbol_order_bound v D δ n e h.hWitness h.hδ h.hD h.h2 h.hTwoVal (div_ne_zero (h.presentedSubmodule.ne 1)
        (h.presentedSubmodule.ne 3))
      (div_ne_zero hPair2 (h.presentedSubmodule.ne 3))
    rw [valuation_order_map_div2 v (h.presentedSubmodule.ne 1) (h.presentedSubmodule.ne 3),
        valuation_order_map_div2 v hPair2 (h.presentedSubmodule.ne 3)] at this
    have hd := HasOrderAtLeast2.div_of_order_le ((HasOrderAtLeast2.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.presentedSubmodule.ne 1) (h.presentedSubmodule.ne 3)))
      (le_of_eq (valuation_order_map_mul4 v (h.presentedSubmodule.ne 1) (h.presentedSubmodule.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [scaledPairSumHalfSymbol] using hd
  have hw := HasOrderAtLeast2.translateWitt hj hjNe
  rw [w.map_mul, w.map_pow]
  refine ((h.coordinate_product_order_bound.mul (hw.pow 7)).mul (HasOrderAtLeast2.self (n746359 w u ^ 3))).mono ?_
  rw [valuation_order_pow17 h.coordinate_sup_ne_zero2, h.hnA]
  have t := h.min_pair_sum_order_coord_order_le (i := 0) (j := 1) (by decide)
  have s := h.min_order_le_pair_sum_order (i := 0) (j := 1) (by decide)
  have exceptionRateNNReal := h.not_all_three_order_excess_pos
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.coord_order_sub_min_nonneg 0; have := h.coord_order_sub_min_nonneg 1; have :=
      h.coord_order_sub_min_nonneg 2; have := h.coord_order_sub_min_nonneg 3
  simp only [orderAdjustedBound]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem swap_pairs_eq_comp_swaps (x : Fin 4 → F) :
    swapPairs3 x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem Good.paired_symbol_order_bound (h : Good v w D δ n e a m0 u)
    (hj : LocalConfiguration D w u → secondaryOrder (w (scaledPairSumHalfSymbol D δ u)) =
        secondaryOrder (v (scaledPairSumHalfSymbol D δ u)))
    (hMaxSwap : Good v w D δ n e a m0 (swapPairs3 u)) :
    HasOrderAtLeast2 (7 * n + min (a - 7 * e) 0) (DiophantineExamples.symbolOrMinorSize D w δ u) := by
  unfold DiophantineExamples.symbolOrMinorSize
  split_ifs with hN
  · exact h.scaled_pair_sum_symbol_order_bound hN (hj hN)
  · exact h.normalizedRankWeight
  · exact hMaxSwap.normalizedRankWeight

theorem Good.paired_max_order_bound_and_ne_zero (h : Good v w D δ n e a m0 u)
    (hj : LocalConfiguration D w u → secondaryOrder (w (scaledPairSumHalfSymbol D δ u)) =
        secondaryOrder (v (scaledPairSumHalfSymbol D δ u)))
    (hMaxSwap : Good v w D δ n e a m0 (swapPairs3 u)) :
    HasOrderAtLeast2 (14 * (7 * n + min (a - 7 * e) 0)) (DiophantineExamples.localValuationBound D w δ u) ∧
        DiophantineExamples.localValuationBound D w δ u ≠ 0 := by
  obtain ⟨eq_zero_of_trace, semiconj, main2⟩ := h.pairMaxRatio
  have hjs := h.paired_symbol_order_bound hj hMaxSwap
  have hPair2 : u 0 + u 1 ≠ 0 := h.presentedSubmodule.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / n746359 w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr hPair2) h.coordinate_sup_ne_zero2
  have hRatioOrder : secondaryOrder (w (u 0 + u 1) / n746359 w u) = secondaryOrder (v (u 0 + u 1)) - m0 := by
    rw [valuation_order_div3 ((w.ne_zero_iff).mpr hPair2) h.coordinate_sup_ne_zero2, h.t2, h.hnA]
  have hPowerRatioNe : ((w (u 0 + u 1) / n746359 w u) ^ 7 * DiophantineExamples.f670928 D w u ^ 2 /
      ValuationComplexes.pairMaxRatio w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.pair_sup_ne_zero))
      (pow_ne_zero _ eq_zero_of_trace))
  have he := h.he; have ha := h.ha
  unfold DiophantineExamples.localValuationBound
  refine ⟨HasOrderAtLeast2.max (HasOrderAtLeast2.max ?_ ?_) (HasOrderAtLeast2.max ?_ ?_), ?_⟩
  · exact ((h.f670928.mul h.o153732).pow 7).mono (by push_cast; omega)
  · refine ((HasOrderAtLeast2.div_of_order_le (((HasOrderAtLeast2.self _).pow 7).mul (h.f670928.pow 2)) (pow_ne_zero 5 eq_zero_of_trace)
      (le_of_eq (valuation_order_pow17 eq_zero_of_trace 5))).pow 7).mono ?_
    rw [hRatioOrder]; push_cast; omega
  · exact (((((HasOrderAtLeast2.self (ValuationComplexes.pairMaxRatio w u)).mono semiconj).mul h.f670928).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hPowerRatioNe) (le_max_of_le_left (le_max_right _ _)))

theorem Good.pairingGrowth (h : Good v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, LocalConfiguration D w (permutePairing t u) →
      secondaryOrder (w (scaledPairSumHalfSymbol D δ (permutePairing t u))) =
          secondaryOrder (v (scaledPairSumHalfSymbol D δ (permutePairing t u)))) :
    HasOrderAtLeast2 (14 * (7 * n + min (a - 7 * e) 0)) (DiophantineExamples.pairingGrowth D w δ u) ∧
        DiophantineExamples.pairingGrowth D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold DiophantineExamples.pairingGrowth
  split_ifs with hz
  · have g : Good v w D δ n e a m0 (permutePairing hz.choose u) := h.comp_perm2 _
    have ga : Good v w D δ n e a m0 (swapPairs3 (permutePairing hz.choose u)) := by
      rw [swap_pairs_eq_comp_swaps]; exact g.comp_perm2 _
    exact g.paired_max_order_bound_and_ne_zero (hj _) ga
  · refine ⟨((HasOrderAtLeast2.max h.f670928 (HasOrderAtLeast2.finset_sup5 fun k =>
      (h.comp_perm2 (Equiv.swap 0 k)).normalizedRankWeight)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.pair_sup_ne_zero)
      (le_max_left _ _)))⟩

end R

end box_integrality

theorem box_integrality : RadiusOrderLowerBound := by
  intro K F _ _ _ _ _ D u hSolution w δ v n e a hP he ha hD hδ hValEq hSumBound4
  have hWitness : ∀ g, size2 (v g) = 0 := hP.1
  have hmem : ∀ g ∈ comparisonList D δ u, secondaryOrder (w g) = secondaryOrder (v g) := fun g hg =>
    (hSumBound4 g (box_integrality.mem_bounded_products_of_mem hg)).1
  have hx : ∀ x y, x ∈ comparisonList D δ u → y ∈ comparisonList D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (hSumBound4 _ (box_integrality.div_mem_bounded_products_of_mem hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hTwoVal : secondaryOrder (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨embedding6, -, hValAux3⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨coordLevel, -, hjNe⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, secondaryOrder (v (u embedding6)) ≤ secondaryOrder (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u embedding6) := by
      rw [← hValAux3]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u embedding6) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (hSolution.ne embedding6)))]; exact hle
    have := box_integrality.valuation_order_nonneg_of_le_one v hWitness (div_ne_zero (hSolution.ne i) (hSolution.ne embedding6))
      (hx _ _ (box_integrality.coord_mem_cone_generators3 D δ u i) (box_integrality.coord_mem_cone_generators3
          D δ u embedding6) (hSolution.ne embedding6) h1)
    rw [box_integrality.valuation_order_map_div2 v (hSolution.ne i) (hSolution.ne embedding6)] at this; omega
  have lv : ∀ i, secondaryOrder (v (u coordLevel)) ≤ secondaryOrder (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u coordLevel) := by
      rw [← hjNe]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact box_integrality.valuation_order_antitone_of_dim_eq ((v.ne_zero_iff).mpr (hSolution.ne i)) (by rw [hWitness, hWitness]) hle
  have hNormV : secondaryOrder (n746359 v u) = secondaryOrder (n746359 w u) := by
    unfold ValuationComplexes.n746359; rw [hValAux3, hjNe, hmem _ (box_integrality.coord_mem_cone_generators3 D δ u embedding6)]
    have := lw coordLevel; have := lv embedding6; omega
  have G : box_integrality.Good v w D δ n e a (secondaryOrder (n746359 w u)) u :=
    { hWitness := hWitness, presentedSubmodule := hSolution, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, hTwoVal := hTwoVal
      t1 := fun i => hmem _ (box_integrality.coord_mem_cone_generators3 D δ u i)
      t2 := fun i j => hmem _ (box_integrality.pair_sum_mem_cone_generators2 D δ u i j)
      hEstimate13 := fun i j => hmem _ (box_integrality.log_deriv_ratio_mem_cone_generators D δ u i j)
      zilber_pink_of_orthogonal_to_both := fun i j k => hmem _ (box_integrality.rank_index_mem_cone_generators D δ u i j k)
      x1 := fun i j => hx _ _ (box_integrality.coord_mem_cone_generators3 D δ u i)
          (box_integrality.coord_mem_cone_generators3 D δ u j) (hSolution.ne j)
      scaled_C_zero_add_beta_le_C_zero_aux := fun i j k =>
        hx _ _ (box_integrality.pair_sum_mem_cone_generators2 D δ u i j)
            (box_integrality.coord_mem_cone_generators3 D δ u k) (hSolution.ne k)
      hnA := rfl
      ord := fun i => by have := hValEq i; unfold DiophantineExamples.normalizedCoordOrder at this; rwa [hNormV] at this }
  obtain ⟨h1, h0⟩ := G.pairingGrowth (fun t _ => hmem _ (box_integrality.scaled_symbol_mem_cone_generators D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end ArithmeticCore.DiophantineExamples
