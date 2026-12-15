/- Reading edition
Combines propagation of maximal coordinates, valuation comparisons along edges and
boundary order bounds with a maximum principle to establish the top-level reduction for
the octic complex.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace top_level_reduction

theorem dim_lt_of_lt_of_valuation_order_eq3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (reduction_main2 : secondaryOrder x =
    secondaryOrder y) (h : x < y) : size2 x < size2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at reduction_main2 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem lt_of_dim_lt2 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem eq_of_dim_eq_of_valuation_order_eq2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder x = secondaryOrder y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem dim_le_of_le19 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem valuation_order_mul27 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem order_mul_eq_zero3 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [secondaryOrder]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [secondaryOrder]
  rw [valuation_order_mul27 h0 h1, hx, hy, add_zero]

theorem order_max_eq_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem char_zero_of_field_algebra {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem direction_two_eq_base_two {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have := char_zero_of_field_algebra (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply eq_of_dim_eq_of_valuation_order_eq2 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.real2, e, S.const]

theorem dim_and_order_one3 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  constructor <;> simp [size2, secondaryOrder] <;> rfl

theorem lt_one_of_dim_neg6 {γ : Γ} (h : size2 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact lt_of_dim_lt2 one_ne_zero (by rw [dim_and_order_one3.1]; exact h) h0

theorem le_one_of_dim_nonpos_order_zero {γ : Γ} (hl : size2 γ ≤ 0) (ho : secondaryOrder γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (lt_one_of_dim_neg6 h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (eq_of_dim_eq_of_valuation_order_eq2 h0 one_ne_zero (h.trans dim_and_order_one3.1.symm)
        (ho.trans dim_and_order_one3.2.symm)).le

theorem dim_nonpos_of_le_one3 {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : size2 γ ≤ 0 :=
  (dim_le_of_le19 h0 h).trans dim_and_order_one3.1.le

theorem direction_lt_one_of_base_lt_one2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} (h : S.projectedUnitValuation g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lt_one_of_dim_neg6
  rw [S.size]
  exact (dim_lt_of_lt_of_valuation_order_eq3 h0 one_ne_zero ((S.real2 g).trans dim_and_order_one3.2.symm) h).trans_eq
    dim_and_order_one3.1

theorem base_le_one_of_direction_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.projectedUnitValuation g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply le_one_of_dim_nonpos_order_zero _ (S.real2 g)
  rw [← S.size d]
  exact dim_nonpos_of_le_one3 ((Valuation.ne_zero_iff _).mpr hg) h

theorem direction_const_le_one_of_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : K)
    (h : S.projectedUnitValuation (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply le_one_of_dim_nonpos_order_zero _ (S.const d c)
  rw [S.size d]
  exact dim_nonpos_of_le_one3 ((Valuation.ne_zero_iff _).mpr hg) h

theorem direction_le_one_of_close_const {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {g : F} (hg : S.projectedUnitValuation g ≤ 1) (c : K)
    (hc : S.projectedUnitValuation (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.projectedUnitValuation (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.projectedUnitValuation g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (direction_const_le_one_of_base S d c h1) (direction_lt_one_of_base_lt_one2 S d hc).le)

theorem valuation_div_le_one_iff {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hWitness : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr hWitness)

theorem get_div_get_mem_bounded_products {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ boundedLaurentProducts 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem coord_eq_generator_at_succ {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (ExistsOcticWithUniqueSingularRoot.comparisonList D δ a ζ).length,
      (ExistsOcticWithUniqueSingularRoot.comparisonList D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (ExistsOcticWithUniqueSingularRoot.comparisonList D δ a ζ).length := by
    simp [ExistsOcticWithUniqueSingularRoot.comparisonList]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.comparisonList]

theorem coord_ratio_mem_box {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ ExistsOcticWithUniqueSingularRoot.pairing_radical_bound D δ a ζ := by
  obtain ⟨hk, hRewrite7⟩ := coord_eq_generator_at_succ D δ a ζ k
  obtain ⟨hi, chartData4⟩ := coord_eq_generator_at_succ D δ a ζ i
  rw [← hRewrite7, ← chartData4]
  exact get_div_get_mem_bounded_products _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem deriv_coord_ratio_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a)
        {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.exists_nondegenerate_index i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [derivativeBracket, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem direction_ratio_le_one_of_base_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ k, a k ≠ 0)
    (hS : ¬ HasNonconstantReduction S a) {i : Fin 4} (hi : S.projectedUnitValuation (a i) =
        n746359 S.projectedUnitValuation a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [HasNonconstantReduction, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine direction_le_one_of_close_const S ?_ c hc d
  rw [valuation_div_le_one_iff _ (hNonzero i), hi]
  exact Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)

theorem base_coord_max_across_edge {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => ExistsOcticWithUniqueSingularRoot.pairing_radical_bound D δ a ζ) (hNonzero : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ HasNonconstantReduction (C.S x) a)
    {i : Fin 4} (hi : (C.S x).projectedUnitValuation (a i) = n746359 (C.S x).projectedUnitValuation a) :
    (C.S y).projectedUnitValuation (a i) = n746359 (C.S y).projectedUnitValuation a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).projectedUnitValuation (a k) ≤ (C.S y).projectedUnitValuation (a i) := by
    intro k
    rw [← valuation_div_le_one_iff _ (hNonzero i)]
    by_cases hki : k = i
    · rw [hki, div_self (hNonzero i), Valuation.map_one]
    apply base_le_one_of_direction_le_one (C.S y) d'
    exact ((hg _ (coord_ratio_mem_box D _ a ζ hki)).2.2).mp
      (direction_ratio_le_one_of_base_max (C.S x) a hNonzero hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).projectedUnitValuation (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem exists_vertex_with_label_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ)
    (hC : Core C) (ha : NondegenerateSolution D a) (hB : base_proof D a ⊆ B) : ∃ x, HasNonconstantReduction (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).projectedUnitValuation (a k)
  have hP : ∀ x, (C.S x).projectedUnitValuation (a i) = n746359 (C.S x).projectedUnitValuation a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact base_coord_max_across_edge a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (deriv_coord_ratio_ne_zero ha hj.symm)
  have hle := direction_ratio_le_one_of_base_max (C.S x) a ha.ne (hno x) (hP x) d j
  rw [valuation_div_le_one_iff _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem valuation_order_inv_of_ne_zero2 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem order_div_eq_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine order_mul_eq_zero3 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [secondaryOrder]
  rw [valuation_order_inv_of_ne_zero2 h1, hy, neg_zero]

theorem order_pow_eq_zero {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [secondaryOrder]
    rfl
  | succ n ih => rw [pow_succ]; exact order_mul_eq_zero3 ih hx

theorem order_finset_sup_eq_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, secondaryOrder (f i) = 0) : secondaryOrder (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show secondaryOrder ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [secondaryOrder]
  | insert b s hb ih => rw [Finset.sup_insert]; exact order_max_eq_zero (h b) ih

theorem aux_orders_zero_of_trivial_order {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, secondaryOrder (w g) = 0)
    (a : Fin 4 → F) :
    secondaryOrder (primaryBoundSquared D w δ a) = 0 ∧ secondaryOrder (secondaryBound D w δ a) = 0 ∧
        secondaryOrder (chartBoundSup D w δ a) = 0 ∧
      secondaryOrder (normalizedFirstMinor D w a) = 0 ∧ secondaryOrder (f670928 D w a) = 0 ∧
          secondaryOrder (normalizedCubicMinor D w δ a 2) = 0 ∧
      secondaryOrder (normalizedCubicMinorSup D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, secondaryOrder (n746359 w b) = 0 := fun b =>
    order_finset_sup_eq_zero _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, secondaryOrder (f670928 D w b) = 0 := fun b =>
    order_div_eq_zero (order_finset_sup_eq_zero _ _ fun q => hw _) (order_pow_eq_zero (hA b) _)
  have hnn : secondaryOrder (o153732 D w a) = 0 :=
    order_div_eq_zero (order_max_eq_zero (hw _) (hw _)) (order_pow_eq_zero (hA a) _)
  have hem : secondaryOrder (e721402 w a) = 0 := order_div_eq_zero (order_max_eq_zero (hw _) (hw _)) (hA a)
  have hnb : secondaryOrder (o097893 w a) = 0 := order_div_eq_zero (hw _) (order_pow_eq_zero (hA a) _)
  have hmn : ∀ k, secondaryOrder (normalizedCubicMinor D w δ a k) = 0 := fun k =>
    order_div_eq_zero (hw _) (order_pow_eq_zero (hA a) _)
  have hjm : secondaryOrder (normalizedCubicMinorSup D w δ a) = 0 := order_finset_sup_eq_zero _ _ hmn
  have hpos : secondaryOrder (p531163 D w a) = 0 := by
    unfold p531163
    refine order_div_eq_zero (order_mul_eq_zero3 (order_pow_eq_zero (hep a) _)
      (order_pow_eq_zero hnb _)) (order_mul_eq_zero3 (order_pow_eq_zero hem _) (order_max_eq_zero hnb ?_))
    exact order_mul_eq_zero3 (hw _) (order_pow_eq_zero hem _)
  have hz2 : secondaryOrder (primaryBoundSquared D w δ a) = 0 := by
    unfold primaryBoundSquared
    refine order_max_eq_zero (order_max_eq_zero (order_pow_eq_zero (order_mul_eq_zero3 hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact order_pow_eq_zero (hw _) _
    · simp [secondaryOrder]
  have hUnit : ∀ b : Fin 4 → F, secondaryOrder (chartBound5 D w δ b) = 0 := fun b => by
    unfold chartBound5
    refine order_mul_eq_zero3 (hA b) ?_
    split_ifs <;> exact hw _
  have hKleinLe : secondaryOrder (chartBoundSup D w δ a) = 0 := order_finset_sup_eq_zero _ _ fun k => hUnit _
  refine ⟨hz2, ?_, hKleinLe, order_div_eq_zero (hw _) (order_pow_eq_zero (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold secondaryBound
  split_ifs
  · exact order_mul_eq_zero3 hnn (hep a)
  · exact hKleinLe

theorem global_orders_zero_of_trivial_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, secondaryOrder (w g) = 0) :
    secondaryOrder (selectedPrimaryBoundSquared D w δ a ζ) = 0 ∧ secondaryOrder (selectedSecondaryBound D w δ a ζ) = 0 := by
  have P := aux_orders_zero_of_trivial_order D w δ hw
  constructor
  · unfold selectedPrimaryBoundSquared
    split_ifs with h1 h2
    · exact (P _).1
    · exact order_pow_eq_zero (order_max_eq_zero (order_mul_eq_zero3 (P _).2.2.2.1 (P a).2.2.2.2.1)
        (order_pow_eq_zero (P _).2.2.2.2.2.1 _)) _
    · exact order_pow_eq_zero (order_max_eq_zero (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold selectedSecondaryBound
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem le_of_dim_eq_order_ge2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder y ≤ secondaryOrder x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem complex_maximum_principle {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (hAtZero3 : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, hAtZero3 x ≠ 0 ∧ secondaryOrder (hAtZero3 x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ size2 (fd x d) = size2 (hAtZero3 x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → secondaryOrder (fd e.1 e.2) < 0 →
      size2 (fd e.1 e.2) < size2 (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ secondaryOrder (fd x d)) :
    ∃ x₀, ∀ x, hAtZero3 x ≤ hAtZero3 x₀ ∧ ∀ d, fd x d ≤ hAtZero3 x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => size2 (hAtZero3 x))
  have hfNeZero2 : ∀ x, hAtZero3 x ≤ hAtZero3 x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (lt_of_dim_lt2 (h0 x₀).1 h (h0 x).1).le
    · exact (eq_of_dim_eq_of_valuation_order_eq2 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨hfNeZero2 x, fun d => ?_⟩⟩
  have hle : size2 (fd x d) ≤ size2 (hAtZero3 x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (lt_of_dim_lt2 (h0 x₀).1 h (hd x d).1).le
  · have reduction_main2 : 0 ≤ secondaryOrder (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', heBound2⟩ := hE
        by_contra hneg
        have h1 : size2 (fd x d) < size2 (fd e'.1 e'.2) := he ⟨x, d⟩ e' heBound2 (not_le.mp hneg)
        have h2 : size2 (fd e'.1 e'.2) ≤ size2 (hAtZero3 x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' heBound2 => hE ⟨e', heBound2⟩
    exact le_of_dim_eq_order_ge2 (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact reduction_main2)

theorem transport_edge_valuation_identities {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : secondaryOrder (w' g) = -secondaryOrder (w g))
    (hl : size2 (w' g) = size2 (w g) - len * secondaryOrder (w g)) :
    (x' = 0 ↔ x = 0) ∧ secondaryOrder x' = -secondaryOrder x ∧ size2 x' = size2 x - len * secondaryOrder x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem global_quantities_edge_laws (hM : EquivalentValuationsAgree) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ) (hz : ζ ^ 8 = -1) (ha : NondegenerateSolution D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((selectedPrimaryBoundSquared D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        selectedPrimaryBoundSquared D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      secondaryOrder (selectedPrimaryBoundSquared D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -secondaryOrder (selectedPrimaryBoundSquared D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      size2 (selectedPrimaryBoundSquared D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        size2 (selectedPrimaryBoundSquared D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * secondaryOrder (selectedPrimaryBoundSquared D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((selectedSecondaryBound D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      secondaryOrder (selectedSecondaryBound D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -secondaryOrder (selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      size2 (selectedSecondaryBound D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        size2 (selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * secondaryOrder (selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := char_zero_of_field_algebra (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, hFirst⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, transport_edge_valuation_identities h1 hFirst (hg g1 hg1).1 (hg g1 hg1).2.1,
    transport_edge_valuation_identities h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem global_orders_nonneg_at_boundary (hF : BoundaryValuationNonneg) (hE : BoxIntegrality) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hm : HasBalancedPairMaxima K a) (hB : base_proof D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ secondaryOrder (selectedPrimaryBoundSquared D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ secondaryOrder (selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', heBound2⟩ => hd e' heBound2
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem two_mem_box {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ pairing_radical_bound D δ a ζ := by
  have hlen : 0 < (comparisonList D δ a ζ).length := by simp [comparisonList]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [comparisonList]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem base_two_eq_root2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ) (x : C.V) :
    (C.S x).projectedUnitValuation 2 = (C.S C.root).projectedUnitValuation 2 := by
  have := char_zero_of_field_algebra (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← direction_two_eq_base_two (C.S c) d', ← direction_two_eq_base_two (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (two_mem_box D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), secondaryOrder ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply eq_of_dim_eq_of_valuation_order_eq2 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem exists_order_zero_sq_root {γ : Γ} (h0 : γ ≠ 0) (reduction_main2 : secondaryOrder γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ secondaryOrder X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at reduction_main2
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem propagate_along_edges {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (hStep17 : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => hStep17 _ d _ d' hb he,
        fun hc => hStep17 _ d' _ d hc (C.symm _ _ he)⟩
  have hRoot5 : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp hRoot5


theorem top_level_reduction2 : TopLevelReduction := by
  intro hFoundation3 hLocal38 hInduct7 hGridBoundary hGlobal hMono K F _ _ _ _ _ D a z B C hz ha hAvoid hB hKey5
  have hCF : CharZero F := char_zero_of_field_algebra (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := complex_maximum_principle C
    (fun x => selectedPrimaryBoundSquared D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z))
    (fun x d => selectedPrimaryBoundSquared D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(hFoundation3 K F D (C.S x) a z 1 hz ha).1,
      (global_orders_zero_of_trivial_order D (C.S x).projectedUnitValuation (C.S x).δ0 a _ (C.S x).real2).1⟩)
    (fun x d => ⟨((hFoundation3 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((hFoundation3 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := global_quantities_edge_laws hMono a _ C hz' ha e e' h
      have hNegReal : ((secondaryOrder (selectedPrimaryBoundSquared D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen hNegReal
      linarith)
    (fun x d h => (global_orders_nonneg_at_boundary hGridBoundary hGlobal a z C hz ha hAvoid hB x d h).1)
  obtain ⟨X, hXZero, hXProp, hX2⟩ := exists_order_zero_sq_root (hFoundation3 K F D (C.S x₀) a z 1 hz ha).1
    (global_orders_zero_of_trivial_order D (C.S x₀).projectedUnitValuation (C.S x₀).δ0 a _ (C.S x₀).real2).1
  have hBAux : ∀ x, IsGlobalPrimaryBound (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨hXZero, hXProp, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨originalWittFamily, hxm⟩ := exists_vertex_with_label_symmetry a (algebraMap K F z) C hKey5 ha hB
  obtain ⟨T, hTDef⟩ : ∃ T, T = (C.S C.root).projectedUnitValuation 2 * X := ⟨_, rfl⟩
  have hLeftNeZero : (C.S C.root).projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hT0 : T ≠ 0 := by rw [hTDef]; exact mul_ne_zero hLeftNeZero hXZero
  have hOrderT2 : secondaryOrder T = 0 := by rw [hTDef]; exact order_mul_eq_zero3 ((C.S C.root).real2 2) hXProp
  have hTMul2 : ∀ x, (C.S x).projectedUnitValuation 2 * X = T := fun x => by rw [hTDef, base_two_eq_root2 a _ C x]
  have hStepAux3 : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [direction_two_eq_base_two (C.S x) d, hTMul2]
  have hCoverOrder : ∀ x, secondaryOrder (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a
      (algebraMap K F z)) = 0 := fun x =>
    (global_orders_zero_of_trivial_order D (C.S x).projectedUnitValuation (C.S x).δ0 a _ (C.S x).real2).2
  have hN : ∀ x d, size2 (max (selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      size2 (max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := hLocal38 K F D (C.S x) a z X hz ha (hBAux x) d
    rw [hTMul2 x] at this
    exact this
  have hMaxNe : ∀ x, max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hT0) (le_max_right _ _))
  have hMaxNe3 : ∀ x d, max (selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hT0) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := complex_maximum_principle C
    (fun x => max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨hMaxNe x, order_max_eq_zero (hCoverOrder x) hOrderT2⟩)
    (fun x d => ⟨hMaxNe3 x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, hZero, -, hl⟩ := global_quantities_edge_laws hMono a _ C hz' ha e e' h
      rcases max_choice (selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have hNonzero : selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [secondaryOrder] at hneg
        have hne' : selectedSecondaryBound D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => hNonzero (hZero.mp h0)
        have hNegReal : ((secondaryOrder (selectedSecondaryBound D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen hNegReal
        refine lt_of_lt_of_le ?_ (dim_le_of_le19 hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, hOrderT2] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (global_orders_nonneg_at_boundary hGridBoundary hGlobal a z C hz ha hAvoid hB x d h).2
      · rw [hm, hOrderT2])
  have hTop : ∀ x, selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : selectedSecondaryBound D (C.S x₁).projectedUnitValuation (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (selectedSecondaryBound D (C.S x₁).projectedUnitValuation (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have hTCompare : ∀ x, T < selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) →
          max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T =
            max (selectedSecondaryBound D (C.S x₁).projectedUnitValuation (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ HasNonconstantReduction (C.S x) a ∧ ∀ d, selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T =
            selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine hInduct7 K F D (C.S x) a z X hz ha (hBAux x) (by rw [hTMul2 x]; exact hlt) (fun d => ?_)
        calc selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (selectedSecondaryBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (selectedSecondaryBound D (C.S x₁).projectedUnitValuation (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have imported_bound_spec := propagate_along_edges C
        (fun x => T < selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) ∧
          max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T =
            max (selectedSecondaryBound D (C.S x₁).projectedUnitValuation (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, imported_bound_spec⟩ := hTCompare x hP.1 hP.2
          obtain ⟨len, hlen, -, hZero, reduction_main2, hl⟩ :=
            global_quantities_edge_laws hMono a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at hZero reduction_main2 hl
          have hed := imported_bound_spec d
          have hCoverNe : selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have hOrderCoord : secondaryOrder (selectedSecondaryBound D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [reduction_main2, hed, hCoverOrder x, neg_zero]
          have hl' : size2 (selectedSecondaryBound D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              size2 (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, hCoverOrder x]; simp
          have hne' : selectedSecondaryBound D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact hCoverNe (hed ▸ hZero.mp h0)
          have hlt' : T < selectedSecondaryBound D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            lt_of_dim_lt2 hne' (by
              rw [hl']; exact dim_lt_of_lt_of_valuation_order_eq3 hT0 hCoverNe (by rw [hOrderT2, hCoverOrder x]) hP.1) hT0
          have hDimMax : size2 (max (selectedSecondaryBound D (C.S y).projectedUnitValuation (C.S y).δ0 a (algebraMap K F z)) T) =
              size2 (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have hMaxEq5 : max (selectedSecondaryBound D (C.S y).projectedUnitValuation (C.S y).δ0 a (algebraMap K F z)) T =
              max (selectedSecondaryBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z)) T :=
            eq_of_dim_eq_of_valuation_order_eq2 (hMaxNe y) (hMaxNe x) (by rw [hDimMax, max_eq_left hP.1.le])
              (by rw [order_max_eq_zero (hCoverOrder y) hOrderT2, order_max_eq_zero (hCoverOrder x) hOrderT2])
          refine ⟨?_, hMaxEq5.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at hMaxEq5
          exact absurd hMaxEq5 (ne_of_lt hP.1))
      exact (hTCompare originalWittFamily (imported_bound_spec originalWittFamily).1 (imported_bound_spec originalWittFamily).2).1 hxm
  refine ⟨⟨originalWittFamily, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨hBAux x₀, hX2.symm, by rw [hTMul2 x₀]; exact (hTop x₀).1,
      fun d => by rw [hStepAux3 x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨hBAux x, hx, by rw [hTMul2 x]; exact (hTop x).1, fun d => by rw [hStepAux3 x d]; exact (hTop x).2 d⟩

end top_level_reduction

theorem top_level_reduction : TopLevelReduction := by
  exact top_level_reduction.top_level_reduction2

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
