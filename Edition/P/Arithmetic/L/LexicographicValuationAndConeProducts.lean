/- Reading edition
Characterizes comparison and multiplication in the valuation group and proves finiteness
and membership results for bounded products of cone generators.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

theorem le_iff_dim_lt_or_eq_and_order_ge2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ size2 a < size2 b ∨
    (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem eq_of_dim_eq_of_valuation_order_eq4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a = size2 b) (h' :
    secondaryOrder a = secondaryOrder b) : a = b :=
  le_antisymm ((le_iff_dim_lt_or_eq_and_order_ge2 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((le_iff_dim_lt_or_eq_and_order_ge2 hb ha).2
      (.inr ⟨h.symm, h'.le⟩))

theorem lt_iff_dim_lt_or_eq_and_order_gt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ size2 a < size2 b ∨
    (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder a) := by
  rw [← not_le, le_iff_dim_lt_or_eq_and_order_ge2 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (size2 a) (size2 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem dim_mul23 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem valuation_order_mul29 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem dim_one17 : size2 1 = 0 := by have := dim_mul23 one_ne_zero one_ne_zero; simp at this; exact this
theorem valuation_order_one5 : secondaryOrder 1 = 0 := by have := valuation_order_mul29 one_ne_zero one_ne_zero; simp at this; exact this
theorem dim_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one17]
  | succ n h => rw [pow_succ, dim_mul23 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem valuation_order_pow16 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ n h => rw [pow_succ, valuation_order_mul29 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem exists_ne_zero_dim_eq_order_zero (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ size2 Y = r ∧ secondaryOrder Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by simp [size2], by simp [secondaryOrder]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem finite_bounded_products (N : ℕ) (L : List F) : (boundedLaurentProducts N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem mem_bounded_products_of_mem4 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem div_mem_bounded_products {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) :
    a / b ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem finite_base_set (u : Fin 4 → F) : (base_proof u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem coord_mem_comparison_list (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ comparisonList D δ u := by
  unfold comparisonList
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem normalized_coord_order_eq_of_agree {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v : Valuation F Γ}
    (h : ∀ g ∈ pairing_radical_bound D δ u, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 →
        v g ≤ 1)) (i : Fin 4) : normalizedCoordOrder w u i = normalizedCoordOrder v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hWitness : n746359 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (div_mem_bounded_products (by norm_num) (coord_mem_comparison_list D δ u k)
        (coord_mem_comparison_list D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mem_bounded_products_of_mem4 (by norm_num) (coord_mem_comparison_list D δ u k))).1
  unfold normalizedCoordOrder
  rw [hWitness, show n746359 w u = w (u j) from hj, e, e]

end ArithmeticCore.DiophantineExamples
