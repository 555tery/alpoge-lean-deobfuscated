/- Reading edition
Combines valuation comparisons, pair permutations, and quadratic correction estimates to
derive the strict pairing gap case from local hypotheses.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace local_to_strict_pairing_gap_case

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem mk_mul_mk2 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem dim_mk (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  simp [size2, mk]

theorem valuationOrder_mk (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  simp [secondaryOrder, mk]

theorem exists_eq_mk (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem mk_le_mk_iff6 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem one_eq_mk_zero : (1 : Γ) = mk 0 0 := rfl

theorem dim_one2 : size2 (1 : Γ) = 0 := by rw [one_eq_mk_zero, dim_mk]

theorem dim_mul24 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hb
  rw [mk_mul_mk2]; simp only [dim_mk]

theorem dim_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one2]
  | succ n ih => rw [pow_succ, dim_mul24 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem dim_le_dim_of_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hb
  rw [mk_le_mk_iff6] at h; simp only [dim_mk]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem valuationOrder_le_of_le_of_dim_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : size2 a = size2 b) :
    secondaryOrder b ≤ secondaryOrder a := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hb
  rw [mk_le_mk_iff6] at h; simp only [dim_mk, valuationOrder_mk] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem lt_of_dim_lt2 {a b : Γ} (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hb
  simp only [dim_mk] at h
  refine not_le.mp fun h' => ?_
  rw [mk_le_mk_iff6] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem dim_neg_of_lt_one_of_order_zero {a : Γ} (ha : a ≠ 0) (h : a < 1) (reduction_main2 : secondaryOrder a = 0) : size2 a < 0 := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  simp only [dim_mk]; simp only [valuationOrder_mk] at reduction_main2
  have hk : k = 0 := by omega
  subst hk
  rw [one_eq_mk_zero] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [mk_le_mk_iff6] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem matchedBasic_comp_perm12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem base_valuation_two_lt_one_and_dim_neg {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) : S.projectedUnitValuation 2 < 1 ∧
        size2 (S.projectedUnitValuation 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNonzero : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, dim_neg_of_lt_one_of_order_zero ((Valuation.ne_zero_iff _).mpr hNonzero) h0 (S.real2 2)⟩

theorem valuation_two_lt_one {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply lt_of_dim_lt2 one_ne_zero
  rw [S.size, dim_one2]; exact (base_valuation_two_lt_one_and_dim_neg S).2

theorem mk_pow2 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [one_eq_mk_zero]
  | succ n ih => rw [pow_succ, ih, mk_mul_mk2]; congr 1 <;> push_cast <;> ring

theorem valuationOrder_pow3 (a : Γ) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, one_eq_mk_zero, valuationOrder_mk]; simp [secondaryOrder]
    · rw [zero_pow hn.ne']; simp [secondaryOrder]
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  rw [mk_pow2, valuationOrder_mk, valuationOrder_mk]; ring

theorem sub_of_dominated_dim_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D) (X : F) (hRBound : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0)
    (hXZero : S.projectedUnitValuation X = pairingGrowth D S.projectedUnitValuation S.δ0 u)
    (hcont : ∀ d, size2 (pairingGrowth D (S.w d) (S.δ d) u) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ pairingGrowth D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, secondaryOrder (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at hXZero; exact hRBound hXZero.symm
  have hdStep : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have hsAux7 : ∀ d, directionalRadiusOrder u S d ≤ secondaryOrder (S.w d X) := by
    intro d
    have hRAux : pairingGrowth D (S.w d) (S.δ d) u ≠ 0 := fun h => hdStep d (le_zero_iff.mp (h ▸ hdom d))
    exact valuationOrder_le_of_le_of_dim_eq (hdStep d) hRAux (hdom d) (by rw [S.size, hXZero, hcont])
  refine ⟨⟨fun d => secondaryOrder (S.w d X), S.fin X, hsAux7, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ secondaryOrder (S.w d X) := fun d => (hfl d) ▸ hsAux7 d
  by_contra hNonzero
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using hNonzero
  exact hNonzero ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem dir_lt_of_base_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (g h : F) (hgh : S.projectedUnitValuation g <
        S.projectedUnitValuation h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.projectedUnitValuation g))
  have hHAux6 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr hHAux6
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hhNonneg2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    obtain ⟨x, k, hx⟩ := exists_eq_mk _ hg0
    obtain ⟨y, j, hy⟩ := exists_eq_mk _ hhNonneg2
    have hk := S.real2 g
    have hj := S.real2 h
    rw [hx, valuationOrder_mk] at hk
    rw [hy, valuationOrder_mk] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, dim_mk, dim_mk]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((mk_le_mk_iff6 y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply lt_of_dim_lt2 hHAux6
  rw [S.size, S.size]; exact hlt

theorem div_lt_div_right_of_ne_zero {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem lt_of_div_lt_div_right {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem tuple_norm_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : NondegenerateSolution D u) (w : Valuation F Γ) :
    n746359 w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem strict_gap_transfers_to_directions (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hnn : o153732 D S.projectedUnitValuation u < f670928 D S.projectedUnitValuation u) :
    ∀ d, pairingGrowth D (S.w d) (S.δ d) u = localValuationBound D (S.w d) (S.δ d) u ∧ o153732 D (S.w d) u < f670928 D (S.w d) u ∧
      (LocalConfiguration D S.projectedUnitValuation u → LocalConfiguration D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2)
  have hPos10 : ArithmeticCore.DiophantineExamples.f670928 D S.projectedUnitValuation u =
      ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2 := hc
  have hDist8 : ∀ i j, ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u i j <
      ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2 →
      ArithmeticCore.DiophantineExamples.pp D (S.w d) u i j < ArithmeticCore.DiophantineExamples.f670928 D (S.w d) u := by
    intro i j h
    unfold ArithmeticCore.DiophantineExamples.pp at h
    have h1 := dir_lt_of_base_lt S d _ _ (lt_of_div_lt_div_right h)
    have h2 : ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2 ≤ ArithmeticCore.DiophantineExamples.f670928 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold ArithmeticCore.DiophantineExamples.pp
    exact div_lt_div_right_of_ne_zero (pow_ne_zero _ (tuple_norm_ne_zero hu _)) h1
  have hMinLtMax : ArithmeticCore.DiophantineExamples.o153732 D (S.w d) u < ArithmeticCore.DiophantineExamples.f670928 D (S.w d) u := by
    have h0 := hnn
    unfold ArithmeticCore.DiophantineExamples.o153732 at h0 ⊢
    rw [hPos10, max_lt_iff] at h0
    exact max_lt (hDist8 0 1 h0.1) (hDist8 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (valuation_two_lt_one S d) (S.ap d) (hF d)).2.2 hMinLtMax,
    hMinLtMax, fun hN => ⟨hMinLtMax, dir_lt_of_base_lt S d _ _ hN.2.1, dir_lt_of_base_lt S d _ _ hN.2.2⟩⟩

theorem small_pair_of_not_controlled (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u) (hN : ¬ LocalConfiguration D S.projectedUnitValuation u) :
    max (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) < n746359 S.projectedUnitValuation u ∨
        max (S.projectedUnitValuation (u 2)) (S.projectedUnitValuation (u 3)) < n746359 S.projectedUnitValuation u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.projectedUnitValuation S.δ0 q0 (base_valuation_two_lt_one_and_dim_neg
      S).1 S.alpha_grade_zero_projection hF0 hLow4 hnn
  have hFourK : pairMaxRatio S.projectedUnitValuation u < 1 := (hT.2.1 hN).1
  have hA : 0 < n746359 S.projectedUnitValuation u := by
    have h0 : 0 < S.projectedUnitValuation (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ 0))
  unfold pairMaxRatio at hFourK
  rw [div_lt_one₀ hA] at hFourK
  exact min_lt_iff.mp hFourK

theorem mk_inv (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mk_mul_mk2, one_eq_mk_zero]; congr 1 <;> ring

theorem order_mul_eq_zero5 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [secondaryOrder]
  rcases eq_or_ne b 0 with rfl | hNonneg6
  · simp [secondaryOrder]
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha0
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hNonneg6
  rw [valuationOrder_mk] at ha hb; rw [mk_mul_mk2, valuationOrder_mk]; omega

theorem order_inv_eq_zero3 {a : Γ} (ha : secondaryOrder a = 0) : secondaryOrder a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [secondaryOrder]
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha0
  rw [valuationOrder_mk] at ha; rw [mk_inv, valuationOrder_mk]; omega

theorem order_div_eq_zero5 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact order_mul_eq_zero5 ha (order_inv_eq_zero3 hb)

theorem order_pow_eq_zero4 {a : Γ} (ha : secondaryOrder a = 0) (n : ℕ) : secondaryOrder (a ^ n) = 0 := by
  rw [valuationOrder_pow3, ha, mul_zero]

theorem order_max_eq_zero4 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero3 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_finset_sup_eq_zero3 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, secondaryOrder (f i) = 0) :
    secondaryOrder (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => secondaryOrder a = 0) ?_ ?_ hf
  · show secondaryOrder ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [secondaryOrder]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem dim_inv9 {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = -size2 a := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  rw [mk_inv, dim_mk, dim_mk]

theorem dim_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  rw [div_eq_mul_inv, dim_mul24 ha (inv_ne_zero hb), dim_inv9 hb]; ring

theorem dim_lt_of_order_eq_of_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : secondaryOrder a = secondaryOrder b)
    (h : a < b) : size2 a < size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hb
  rw [valuationOrder_mk, valuationOrder_mk] at ho; simp only [dim_mk]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((mk_le_mk_iff6 _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem controlled_pair_values_and_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (hN : LocalConfiguration D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (n746359 w u = w (u 1) ∨ n746359 w u = w (u 3)) ∧
      w (u 1) ≤ n746359 w u ∧ w (u 3) ≤ n746359 w u ∧ pairMaxRatio w u = w (u 1) * w (u 3) / n746359 w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : n746359 w u = w (u 1) ∨ n746359 w u = w (u 3) := by
    unfold n746359; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have hThirtyLe : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hAux2 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have routing_index_count_le_two_pow_T := hle 3
  unfold pairMaxRatio; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 routing_index_count_le_two_pow_T
  · rw [min_eq_right routing_index_count_le_two_pow_T, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ hAux2]
  · rw [min_eq_left l1, mul_div_mul_right _ _ hThirtyLe]

theorem normalized_pair_product_le_scale {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / n746359 w u ^ 2 ≤ pairMaxRatio w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (n746359 w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < n746359 w u := zero_lt_iff.mpr h0
  unfold pairMaxRatio
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / n746359 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / n746359 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / n746359 w u * (w (u 3) / n746359 w u) ≤ w (u 1) / n746359 w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / n746359 w u * (w (u 3) / n746359 w u) ≤ w (u 3) / n746359 w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem cancel_norm_powers_six_eight {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem scaled_half_symbol_change_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (scaledPairSumHalfSymbol D δ' u - scaledPairSumHalfSymbol D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, hHAux6⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := hHAux6 ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, scaledPairSumHalfSymbol D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [scaledPairSumHalfSymbol, halfSymbol, symbol]; rw [← hgd, ← hHAux6, hcd]; ring
  have key : scaledPairSumHalfSymbol D δ' u - scaledPairSumHalfSymbol D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * logDeriv2 D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * logDeriv2 D g := by
    rw [e1, e1]; unfold logDeriv2; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← hHAux6, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem error_terms_lt_scaled_half_symbol {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F)
    (reduction_main2 : ∀ g, secondaryOrder (w g) = 0) (hN : LocalConfiguration D w u)
    (hT : (pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8 ≠ 0)
    (hjs : symbolOrMinorSize D w δ u < pairMaxRatio w u * f670928 D w u)
    (hR : (f670928 D w u * o153732 D w u) ^ 7 < (pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8)
    (htLower : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 <
      (pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3)) < w (scaledPairSumHalfSymbol D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D ((u 0 + u 1) / u 3)) < w (scaledPairSumHalfSymbol D δ u) := by
  obtain ⟨e0, e2, hA, hOneAdd, hThreeBound, hFourK⟩ := controlled_pair_values_and_scale u hu w hN
  have hb1 := hN.2.1
  have hBBound := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have hNz : n746359 w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have hDegMaxNe : pairMaxRatio w u * f670928 D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have hDegScaleNe : pairMaxRatio w u ≠ 0 := left_ne_zero_of_mul hDegMaxNe
  have hPos10 : f670928 D w u ≠ 0 := right_ne_zero_of_mul hDegMaxNe
  have hLeftAux4 : symbolOrMinorSize D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have hLeftEq3 : symbolOrMinorSize D w δ u = w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7) * n746359 w u ^ 3 := by
    simp only [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, hN, ↓reduceIte]
  have hIndexJ : w (scaledPairSumHalfSymbol D δ u) ≠ 0 := by
    intro h0; apply hLeftAux4; rw [hLeftEq3, map_mul, map_pow, h0]; simp
  have hProdBound : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have lowerSemicontinuous : size2 (pairMaxRatio w u) = size2 (w (u 1)) + size2 (w (u 3)) - 2 * size2 (n746359 w u) := by
    rw [hFourK, dim_div (mul_ne_zero hx hy) (pow_ne_zero _ hNz), dim_mul24 hx hy,
      dim_pow hNz]; push_cast; ring
  have hDimSymbolEq : size2 (symbolOrMinorSize D w δ u) = 2 * size2 (w (u 1)) + 2 * size2 (w (u 3)) +
      7 * size2 (w (scaledPairSumHalfSymbol D δ u)) + 3 * size2 (n746359 w u) := by
    rw [hLeftEq3, map_mul, hProdBound, map_pow,
      dim_mul24 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hIndexJ))
        (pow_ne_zero _ hNz),
      dim_mul24 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hIndexJ),
      dim_mul24 (pow_ne_zero _ hx) (pow_ne_zero _ hy), dim_pow hx, dim_pow hy, dim_pow hIndexJ, dim_pow hNz]
    push_cast; ring
  have hBasic2 : size2 ((pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8) =
      6 * size2 (pairMaxRatio w u) + 6 * size2 (f670928 D w u) + 8 * size2 (symbolOrMinorSize D w δ u) := by
    rw [dim_mul24 (pow_ne_zero _ hDegMaxNe) (pow_ne_zero _ hLeftAux4), dim_pow hDegMaxNe, dim_pow hLeftAux4,
      dim_mul24 hDegScaleNe hPos10]; push_cast; ring
  have hDimSymbolLe : size2 (symbolOrMinorSize D w δ u) ≤ size2 (pairMaxRatio w u) + size2 (f670928 D w u) := by
    rw [← dim_mul24 hDegScaleNe hPos10]; exact dim_le_dim_of_le hLeftAux4 hDegMaxNe hjs.le
  have hDimSumLt1 : size2 (w (u 0 + u 1)) < size2 (w (u 1)) :=
    dim_lt_of_order_eq_of_lt hb hx (by rw [reduction_main2, reduction_main2]) hb1
  have hDimSumLt3 : size2 (w (u 0 + u 1)) < size2 (w (u 3)) :=
    dim_lt_of_order_eq_of_lt hb hy (by rw [reduction_main2, reduction_main2]) hBBound
  have hlAux : size2 (n746359 w u) = size2 (w (u 1)) ∨ size2 (n746359 w u) = size2 (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have hDimU1Le : size2 (w (u 1)) ≤ size2 (n746359 w u) := dim_le_dim_of_le hx hNz hOneAdd
  have hDimU3Le : size2 (w (u 3)) ≤ size2 (n746359 w u) := dim_le_dim_of_le hy hNz hThreeBound
  have saturated_subring_count_le : w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3)) < w (scaledPairSumHalfSymbol D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (logDeriv2 D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply hIndexJ; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hProdNe4 : w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have hDimPair13 : size2 (pp D w u 1 3) = size2 (w (u 1)) + size2 (w (u 3)) +
        7 * size2 (w (logDeriv2 D (u 1 / u 3))) - 2 * size2 (n746359 w u) := by
      unfold pp
      rw [dim_div hProdNe4 (pow_ne_zero _ hNz), map_mul, map_mul, map_pow,
        dim_mul24 (mul_ne_zero hx hy) (pow_ne_zero _ ho), dim_mul24 hx hy, dim_pow ho, dim_pow hNz]
      push_cast; ring
    have l1 := dim_le_dim_of_le (by unfold pp; exact div_ne_zero hProdNe4 (pow_ne_zero _ hNz)) hPos10 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have eq_zero_of_vanishing_on_point_tower : size2 (w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3))) =
        size2 (w (u 0 + u 1)) - size2 (w (u 1)) - size2 (w (u 3)) + size2 (w (logDeriv2 D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, dim_mul24 (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        dim_div hb (mul_ne_zero hx hy), dim_mul24 hx hy]; ring
    have routing_lower_bound := dim_le_dim_of_le hIndexJ hM hc
    have hPos12 : (w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb hNz)) (pow_ne_zero _ hPos10))
        (pow_ne_zero _ hDegScaleNe)
    have le_exp_neg_one_of_lt_one2 : size2 (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7) =
        7 * (7 * (size2 (w (u 0 + u 1)) - size2 (n746359 w u)) + 2 * size2 (f670928 D w u) - 5 * size2 (pairMaxRatio w u)) := by
      rw [dim_pow hPos12, dim_div (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb hNz))
        (pow_ne_zero _ hPos10)) (pow_ne_zero _ hDegScaleNe),
        dim_mul24 (pow_ne_zero _ (div_ne_zero hb hNz)) (pow_ne_zero _ hPos10),
        dim_pow (div_ne_zero hb hNz), dim_pow hPos10, dim_pow hDegScaleNe, dim_div hb hNz]
      push_cast; ring
    have hlt : (pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8 <
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 := by
      apply lt_of_dim_lt2 (pow_ne_zero _ hPos12)
      rw [hBasic2, le_exp_neg_one_of_lt_one2, hDimSymbolEq, lowerSemicontinuous]
      rw [lowerSemicontinuous] at hDimSymbolLe
      rcases hlAux with h | h <;> linarith
    exact absurd htLower (not_lt.mpr hlt.le)
  refine ⟨saturated_subring_count_le, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have hPair2 := hu.off 0 1 (by decide)
  have hDEstimate : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hDerivRatioOne : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have hBlockIdentity : (u 0 + u 1) / (u 1 * u 3) * logDeriv2 D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold logDeriv2; rw [hDEstimate]; field_simp
  have hBlockIdentityAlt : (u 0 + u 1) / (u 1 * u 3) * logDeriv2 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold logDeriv2; rw [hDerivRatioOne]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← hBlockIdentityAlt] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * logDeriv2 D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le saturated_subring_count_le (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [hBlockIdentity, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have hC23LtC02 : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply hIndexJ; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have hEqCoord : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply hIndexJ; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have hBlock01Val : w (logDeriv2 D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold logDeriv2; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have hBlock23Val : w (logDeriv2 D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold logDeriv2; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have hComboLt : w (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hBlock01Val, e0, pow_two]
  have hBlock23Prod : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hBlock23Val, e2, pow_two]
  have hInvBounds : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / n746359 w u ^ 2 := by
    unfold pp; rw [hComboLt]
  have hPP23Le : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / n746359 w u ^ 2 := by
    unfold pp; rw [hBlock23Prod]
  have hPair01Ne : pp D w u 0 1 ≠ 0 := by
    rw [hInvBounds]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hEqCoord))
      (pow_ne_zero _ hNz)
  have hPair23Ne : pp D w u 2 3 ≠ 0 := by
    rw [hPP23Le]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hC23LtC02))
      (pow_ne_zero _ hNz)
  have hDimPair01 : size2 (pp D w u 0 1) =
      2 * size2 (w (u 1)) + 7 * size2 (w (D (u 0 / u 1))) - 2 * size2 (n746359 w u) := by
    rw [hInvBounds, dim_div (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hEqCoord))
      (pow_ne_zero _ hNz), dim_mul24 (pow_ne_zero _ hx) (pow_ne_zero _ hEqCoord), dim_pow hx,
      dim_pow hEqCoord, dim_pow hNz]; push_cast; ring
  have hDimPair23 : size2 (pp D w u 2 3) =
      2 * size2 (w (u 3)) + 7 * size2 (w (D (u 2 / u 3))) - 2 * size2 (n746359 w u) := by
    rw [hPP23Le, dim_div (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hC23LtC02))
      (pow_ne_zero _ hNz), dim_mul24 (pow_ne_zero _ hy) (pow_ne_zero _ hC23LtC02), dim_pow hy,
      dim_pow hC23LtC02, dim_pow hNz]; push_cast; ring
  have hPair01Le : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have hPair23Le2 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have hMinNe : o153732 D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hPair01Ne) hPair01Le)
  have hDimPair01Le := dim_le_dim_of_le hPair01Ne hMinNe hPair01Le
  have hDimPair23Le := dim_le_dim_of_le hPair23Ne hMinNe hPair23Le2
  have lc := dim_le_dim_of_le hIndexJ (div_ne_zero hC23LtC02 hx) hc
  have hDimRatioLe := dim_le_dim_of_le hIndexJ (div_ne_zero hEqCoord hy) hc3
  rw [dim_div hC23LtC02 hx] at lc
  rw [dim_div hEqCoord hy] at hDimRatioLe
  have hRBound : f670928 D w u * o153732 D w u ≠ 0 := mul_ne_zero hPos10 hMinNe
  have lR : size2 ((f670928 D w u * o153732 D w u) ^ 7) = 7 * (size2 (f670928 D w u) + size2 (o153732 D w u)) := by
    rw [dim_pow hRBound, dim_mul24 hPos10 hMinNe]; push_cast; ring
  have hNormOrderZero : secondaryOrder (n746359 w u) = 0 := order_finset_sup_eq_zero3 _ _ (fun i _ => reduction_main2 _)
  have hPairOrderZero : ∀ i j, secondaryOrder (pp D w u i j) = 0 := fun i j =>
    order_div_eq_zero5 (reduction_main2 _) (order_pow_eq_zero4 hNormOrderZero 2)
  have hMaxComboOrderZero : secondaryOrder (f670928 D w u) = 0 := order_finset_sup_eq_zero3 _ _ (fun c _ => hPairOrderZero c.1 c.2)
  have hMinOrderZero : secondaryOrder (o153732 D w u) = 0 := order_max_eq_zero4 (hPairOrderZero 0 1) (hPairOrderZero 2 3)
  have hDegOrderZero : secondaryOrder (pairMaxRatio w u) = 0 := order_div_eq_zero5 (order_min_eq_zero3
    (order_max_eq_zero4 (reduction_main2 _) (reduction_main2 _)) (order_max_eq_zero4 (reduction_main2 _)
        (reduction_main2 _))) hNormOrderZero
  have hSymbolOrderZero : secondaryOrder (symbolOrMinorSize D w δ u) = 0 := by
    rw [hLeftEq3]; exact order_mul_eq_zero5 (reduction_main2 _) (order_pow_eq_zero4 hNormOrderZero 3)
  have hlt := dim_lt_of_order_eq_of_lt (pow_ne_zero _ hRBound) hT
    (by rw [order_pow_eq_zero4 (order_mul_eq_zero5 hMaxComboOrderZero hMinOrderZero),
      order_mul_eq_zero5 (order_pow_eq_zero4 (order_mul_eq_zero5 hDegOrderZero hMaxComboOrderZero) 6)
        (order_pow_eq_zero4 hSymbolOrderZero 8)]) hR
  rw [lR, hBasic2] at hlt
  rw [lowerSemicontinuous] at hDimSymbolLe
  have hValueOne : size2 (w (u 1)) + size2 (w (u 3)) - 2 * size2 (n746359 w u) ≤ 0 := by linarith
  have hjn : size2 (symbolOrMinorSize D w δ u) ≤ size2 (o153732 D w u) := by
    rw [hDimSymbolEq]; rcases hlAux with h | h <;> linarith
  rw [lowerSemicontinuous] at hlt
  nlinarith

theorem exists_radius_witness_of_controlled (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u) (hN : LocalConfiguration D S.projectedUnitValuation u) :
    ∃ X : F, S.projectedUnitValuation X = pairingGrowth D S.projectedUnitValuation S.δ0 u ∧
        ∀ d, S.w d X ≤ pairingGrowth D (S.w d) (S.δ d) u := by
  have hTwoLt : S.projectedUnitValuation 2 < 1 := (base_valuation_two_lt_one_and_dim_neg S).1
  obtain ⟨hRadius, hjs, hR, htLower⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.projectedUnitValuation S.δ0 q0 hTwoLt S.alpha_grade_zero_projection hF0 hLow4 hnn).2.2 hN
  have hRBound : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 :=
      (hL.2.1 K F D u hu S.projectedUnitValuation S.δ0 q0 hTwoLt S.alpha_grade_zero_projection hF0).1
  rw [hRadius] at hRBound hR htLower
  obtain ⟨hs1, hSqrtLe4⟩ := error_terms_lt_scaled_half_symbol u hu S.projectedUnitValuation S.δ0 S.real2 hN hRBound hjs hR htLower
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.projectedUnitValuation u c.1 c.2)
  have hep : f670928 D S.projectedUnitValuation u = pp D S.projectedUnitValuation u c.1 c.2 := hc
  have hNz : ∀ w : Valuation F Γ, n746359 w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [hRadius]
    obtain ⟨-, -, -, -, -, hFourK⟩ := controlled_pair_values_and_scale u hu S.projectedUnitValuation hN
    have hLeftEq3 : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u =
        S.projectedUnitValuation ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7) * n746359 S.projectedUnitValuation u ^ 3 := by
      simp only [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, hN, ↓reduceIte]
    rw [hFourK, hep, hLeftEq3]
    unfold pp
    rw [cancel_norm_powers_six_eight (hNz _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have hComparison37 := scaled_half_symbol_change_le u hu S.projectedUnitValuation S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have hAuxBound15 : S.projectedUnitValuation (scaledPairSumHalfSymbol D (S.δ d) u - scaledPairSumHalfSymbol D S.δ0 u) <
        S.projectedUnitValuation (scaledPairSumHalfSymbol D S.δ0 u) :=
      lt_of_le_of_lt hComparison37 (max_lt hs1 hSqrtLe4)
    have hJNonneg : S.projectedUnitValuation (scaledPairSumHalfSymbol D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hAuxBound15)
    have hScaledSymbolNe : S.w d (scaledPairSumHalfSymbol D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp hJNonneg)
    have hScaledSymbolDiffLt : S.w d (scaledPairSumHalfSymbol D (S.δ d) u - scaledPairSumHalfSymbol D S.δ0 u) <
        S.w d (scaledPairSumHalfSymbol D S.δ0 u) := by
      rcases eq_or_ne (scaledPairSumHalfSymbol D (S.δ d) u - scaledPairSumHalfSymbol D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr hScaledSymbolNe
      apply lt_of_dim_lt2 hScaledSymbolNe
      rw [S.size, S.size]
      exact dim_lt_of_order_eq_of_lt ((Valuation.ne_zero_iff _).mpr h) hJNonneg
        (by rw [S.real2, S.real2]) hAuxBound15
    have hScaledSymbolEq : S.w d (scaledPairSumHalfSymbol D (S.δ d) u) = S.w d (scaledPairSumHalfSymbol D S.δ0 u) := by
      have : scaledPairSumHalfSymbol D (S.δ d) u = scaledPairSumHalfSymbol D S.δ0 u + (scaledPairSumHalfSymbol D
          (S.δ d) u - scaledPairSumHalfSymbol D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ hScaledSymbolDiffLt]
    obtain ⟨hRAux, -, hNBound2⟩ := strict_gap_transfers_to_directions hL u hu S q0 q hB hF0 hF hnn d
    have hLeftEq3 : symbolOrMinorSize D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3 := by
      simp only [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, hNBound2 hN, ↓reduceIte]
    rw [hRAux]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [hLeftEq3]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / n746359 (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [cancel_norm_powers_six_eight (hNz _)]
          simp only [map_mul, map_pow, hScaledSymbolEq]
      _ ≤ (pairMaxRatio (S.w d) u * f670928 D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (normalized_pair_product_le_scale u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem dir_eq_base_on_constants {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := exists_eq_mk _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := exists_eq_mk _ ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr h)
  have h1 := S.const d c
  have h2 := S.real2 (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, valuationOrder_mk] at h1
  rw [hy, valuationOrder_mk] at h2
  rw [hx, hy, dim_mk, dim_mk] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem last_pair_maximal_of_first_small {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < n746359 v u) (h1 : v (u 1) < n746359 v u) :
    v (u 3) = n746359 v u ∧ v (u 2) = n746359 v u ∧ v (u 0 + u 1) < n746359 v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < n746359 v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < n746359 v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ n746359 v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = n746359 v u := by
    by_contra h3
    have hTLe : v (u 3) < n746359 v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < n746359 v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' hTLe)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < n746359 v u := by
      fin_cases k
      exacts [h0, h1, h2', hTLe]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem scale_eq_of_first_pair_small {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = n746359 v u) (hPair2 : max (v (u 0)) (v (u 1)) < n746359 v u) :
    pairMaxRatio v u = max (v (u 0)) (v (u 1)) / n746359 v u := by
  unfold pairMaxRatio
  rw [min_eq_left (hPair2.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem pair_power_identities_of_sum_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (i j : Fin 4)
    (h3 : v (u 3) = n746359 v u) (hPair2 : max (v (u 0)) (v (u 1)) < n746359 v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * logDeriv2 D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (pairMaxRatio v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / n746359 v u) ^ 7 * f670928 D v u ^ 2 / pairMaxRatio v u ^ 5) ^ 7 =
      (pairMaxRatio v u * f670928 D v u) ^ 14 := by
  have hFourK : pairMaxRatio v u = v (u 0 + u 1) / n746359 v u := by rw [scale_eq_of_first_pair_small v u h3 hPair2, hs]
  have hN : n746359 v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / n746359 v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, hFourK]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (n746359 v u * n746359 v u ^ 2) ^ 14 = n746359 v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [hFourK]
    have h7 : (v (u 0 + u 1) / n746359 v u) ^ 7 =
        (v (u 0 + u 1) / n746359 v u) ^ 2 * (v (u 0 + u 1) / n746359 v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem dir_sum_eq_max_of_constant_residue {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1)
    (hPair2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1)) (hControl4 :
        S.projectedUnitValuation (u 1) ≤ S.projectedUnitValuation (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have hA7 : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.projectedUnitValuation (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.projectedUnitValuation e < S.projectedUnitValuation (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := dir_lt_of_base_lt S d _ _ he0
  have ha0 : S.projectedUnitValuation a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.projectedUnitValuation (a * u 1) = S.projectedUnitValuation (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq hPair2.symm), hPair2]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have hNonneg6 : 1 ≤ S.projectedUnitValuation (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.projectedUnitValuation ((a + 1) * u 1) = S.projectedUnitValuation (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le hControl4)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact hControl4
  have hDep2 : S.w d a = 1 := by rw [ha, dir_eq_base_on_constants S d c, ← ha, ha0]
  have hBounded3 : 1 ≤ S.w d (a + 1) := by rw [hA7, dir_eq_base_on_constants S d, ← hA7]; exact hNonneg6
  have hEqCoord : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hDep2, one_mul]; exact hed),
      map_mul, hDep2, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left hBounded3 _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [hEqCoord, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left hBounded3 _)

theorem exists_witness_of_small_regular_pair (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u) (hN : ¬ LocalConfiguration D S.projectedUnitValuation u)
    (h12 : max (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) < n746359 S.projectedUnitValuation u)
    (hnb : ¬ (S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) ∧ S.projectedUnitValuation (u 0) <
        n746359 S.projectedUnitValuation u ∧
      ∀ c : K, ¬ S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.projectedUnitValuation X = pairingGrowth D S.projectedUnitValuation S.δ0 u ∧
        ∀ d, S.w d X ≤ pairingGrowth D (S.w d) (S.δ d) u := by
  have hU0Lt : S.projectedUnitValuation (u 0) < n746359 S.projectedUnitValuation u := lt_of_le_of_lt (le_max_left _ _) h12
  have hOneAdd : S.projectedUnitValuation (u 1) < n746359 S.projectedUnitValuation u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := last_pair_maximal_of_first_small S.projectedUnitValuation u hu.eq hU0Lt hOneAdd
  have hLt03 : S.projectedUnitValuation (u 0) < S.projectedUnitValuation (u 3) := hU0Lt.trans_eq h3.symm
  have h13 : S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 3) := hOneAdd.trans_eq h3.symm
  have hControl4 : S.projectedUnitValuation (u 1) ≤ S.projectedUnitValuation (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.projectedUnitValuation (u 0 + u 1) = max (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) := by
    rcases lt_or_ge (S.projectedUnitValuation (u 1)) (S.projectedUnitValuation (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) hControl4
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
  have hep : f670928 D S.projectedUnitValuation u = pp D S.projectedUnitValuation u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.projectedUnitValuation S.δ0 q0 (base_valuation_two_lt_one_and_dim_neg
      S).1 S.alpha_grade_zero_projection hF0 hLow4 hnn).2.1 hN
  obtain ⟨hNz2, -⟩ := pair_power_identities_of_sum_max D S.projectedUnitValuation u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [hNz2, hT.2, hep]
  have hStepLe9 : S.w d (u 3) ≤ n746359 (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hdNonneg := dir_lt_of_base_lt S d _ _ hLt03
  have hBasicBound := dir_lt_of_base_lt S d _ _ h13
  obtain ⟨hThree2, -, -⟩ :=
    last_pair_maximal_of_first_small (S.w d) u hu.eq (hdNonneg.trans_le hStepLe9) (hBasicBound.trans_le hStepLe9)
  have hMaxLtNorm : max (S.w d (u 0)) (S.w d (u 1)) < n746359 (S.w d) u := (max_lt hdNonneg hBasicBound).trans_eq hThree2
  have hs2 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) with h | h | h
    · have h' := dir_lt_of_base_lt S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra hNonzero
        push Not at hNonzero
        exact hnb ⟨h, hU0Lt, fun c => not_lt.mpr (hNonzero c)⟩
      exact dir_sum_eq_max_of_constant_residue S d u (hu.ne 1) c0 hc0 h hControl4
    · have h' := dir_lt_of_base_lt S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨hMulAux, htLower⟩ := pair_power_identities_of_sum_max D (S.w d) u hu c.1 c.2 hThree2 hMaxLtNorm hs2
  obtain ⟨hRAux, -, -⟩ := strict_gap_transfers_to_directions hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [hMulAux, hRAux]
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ htLower.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem univ_sup_comp_perm {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem tuple_norm_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u :=
  univ_sup_comp_perm (fun i => w (u i)) σ

theorem pp_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [tuple_norm_comp_perm]; rfl

theorem pairing_sup_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  simp only [pp_comp_perm2]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem paired_bound_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    o153732 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w u := by
  unfold o153732
  rw [pp_comp_perm2, pp_comp_perm2]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have hSumEstimate3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, hSumEstimate3]
  exact max_comm _ _

theorem controlled_approx_swap_pairs_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) :
    LocalConfiguration D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ LocalConfiguration D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have hSumEstimate3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold LocalConfiguration
  rw [paired_bound_swap_pairs, pairing_sup_comp_perm2]
  simp only [Function.comp_apply, s0, s1, hSumEstimate3]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem swap_pairs_preserves_gap_data (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) :
    (ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u → ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 (u ∘
        ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, n746359 w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = n746359 w u ∧
      o153732 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w u ∧
          f670928 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = f670928 D w u ∧
      (LocalConfiguration D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ LocalConfiguration D w u) := by
  refine ⟨fun hLow4 => ?_, fun w => ⟨tuple_norm_comp_perm w u _, paired_bound_swap_pairs D w u,
    pairing_sup_comp_perm2 D w u _, controlled_approx_swap_pairs_iff u hu w⟩⟩
  have hR : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 :
      Perm (Fin 4))) = pairingGrowth D S.projectedUnitValuation S.δ0 u :=
    (hL.2.1 K F D u hu S.projectedUnitValuation S.δ0 q0 (base_valuation_two_lt_one_and_dim_neg S).1
        S.alpha_grade_zero_projection hF0).2.1 _
  unfold ActiveKeysBounded at hLow4 ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 :
      Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact hLow4 _ E hE

theorem log_deriv_div9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold logDeriv2
  rw [e]
  field_simp
  ring

theorem base_witness_of_nonconstant_residue (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u)
    (hPair2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1)) (hU0Lt : S.projectedUnitValuation (u 0) <
        n746359 S.projectedUnitValuation u)
    (hres : ∀ c : K, ¬ S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ LocalConfiguration D S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 3) =
        n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 2) = n746359 S.projectedUnitValuation u ∧
      S.projectedUnitValuation (logDeriv2 D (u 0 / u 1)) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ∧
          f670928 D S.projectedUnitValuation u = pp D S.projectedUnitValuation u 1 3 ∧
      S.projectedUnitValuation ((logDeriv2 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) =
          pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hNonzero := hu.ne
  have h2 : S.projectedUnitValuation 2 < 1 := (base_valuation_two_lt_one_and_dim_neg S).1
  obtain ⟨hT1, hUpperBound, -⟩ := hL.2.2.2.2.2 K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.alpha_grade_zero_projection hF0 hLow4 hnn
  have hPAux3 : S.projectedUnitValuation (u 0 + u 1) = S.projectedUnitValuation (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [hNonzero 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.projectedUnitValuation.map_add _ _).trans (by rw [hPair2, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.projectedUnitValuation (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNonzero 1)
    calc S.projectedUnitValuation (u 0 + u 1) / S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 1) /
        S.projectedUnitValuation (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ LocalConfiguration D S.projectedUnitValuation u := fun h => (lt_irrefl _ (hPAux3 ▸ h.2.1))
  obtain ⟨hValueOne, hRadius⟩ := hUpperBound hN
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (u i))
  have hOneAdd : S.projectedUnitValuation (u 1) < n746359 S.projectedUnitValuation u := hPair2 ▸ hU0Lt
  have h23 : S.projectedUnitValuation (u 2 + u 3) < n746359 S.projectedUnitValuation u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, hPAux3]; exact hOneAdd
  have hControl : (Finset.univ.sup fun i => S.projectedUnitValuation (u i)) = n746359 S.projectedUnitValuation u := rfl
  rw [hControl] at hiBound3
  have hB2EqB3 : S.projectedUnitValuation (u 2) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 3) =
      n746359 S.projectedUnitValuation u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hiBound3
    · exact absurd hiBound3 (ne_of_gt hU0Lt)
    · exact absurd hiBound3 (ne_of_gt hOneAdd)
    · refine ⟨hiBound3.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.projectedUnitValuation.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← hiBound3]; exact h23),
        Valuation.map_neg, ← hiBound3]
    · refine ⟨?_, hiBound3.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.projectedUnitValuation.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← hiBound3]; exact h23),
        Valuation.map_neg, ← hiBound3]
  obtain ⟨hu2, hu3⟩ := hB2EqB3
  have hNBound : n746359 S.projectedUnitValuation u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 3)
  have hFourK : pairMaxRatio S.projectedUnitValuation u = S.projectedUnitValuation (u 1) / n746359 S.projectedUnitValuation u := by
    unfold pairMaxRatio; rw [hPair2, max_self, hu2, hu3, max_self, min_eq_left hOneAdd.le]
  have hom : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i) - logDeriv2 D (u j) := fun i j =>
    log_deriv_div9 D (hNonzero i) (hNonzero j)
  have hpp : ∀ i j, pp D S.projectedUnitValuation u i j =
      S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) * S.projectedUnitValuation (logDeriv2 D (u i) -
          logDeriv2 D (u j)) ^ 7 / n746359 S.projectedUnitValuation u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.projectedUnitValuation (logDeriv2 D (u 0) - logDeriv2 D (u 1)) with hx
  set y := S.projectedUnitValuation (logDeriv2 D (u 2) - logDeriv2 D (u 3)) with hy
  set m := S.projectedUnitValuation (logDeriv2 D (u 1) - logDeriv2 D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have hCubeLower : ∀ i, S.projectedUnitValuation (logDeriv2 D (u i) - logDeriv2 D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : logDeriv2 D (u 0) - logDeriv2 D (u 3) = (logDeriv2 D (u 0) - logDeriv2 D (u 1)) + (logDeriv2 D (u 1) -
        logDeriv2 D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.projectedUnitValuation.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have hBlockDiffLe : ∀ i j, S.projectedUnitValuation (logDeriv2 D (u i) - logDeriv2 D (u j)) ≤ Q := by
    intro i j
    have e : logDeriv2 D (u i) - logDeriv2 D (u j) =
        (logDeriv2 D (u i) - logDeriv2 D (u 3)) - (logDeriv2 D (u j) - logDeriv2 D (u 3)) := by ring
    rw [e]; exact S.projectedUnitValuation.map_sub_le (hCubeLower i) (hCubeLower j)
  have hIdem : ∀ i j, S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) =
      S.projectedUnitValuation (u 1) * n746359 S.projectedUnitValuation u →
      pp D S.projectedUnitValuation u i j = pairMaxRatio S.projectedUnitValuation u * S.projectedUnitValuation
          (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, hFourK, mul_div_right_comm, sq, mul_div_mul_right _ _ hNBound]
  have hdiag : ∀ i, pp D S.projectedUnitValuation u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.projectedUnitValuation u i j = pp D S.projectedUnitValuation u j i := by
    intro i j; rw [hpp, hpp, S.projectedUnitValuation.map_sub_swap, mul_comm (S.projectedUnitValuation (u i))]
  have hb01 : pp D S.projectedUnitValuation u 0 1 ≤ max (o153732 D S.projectedUnitValuation u)
      (pairMaxRatio S.projectedUnitValuation u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have hVal23Eq : pp D S.projectedUnitValuation u 2 3 ≤ max (o153732 D S.projectedUnitValuation u)
      (pairMaxRatio S.projectedUnitValuation u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) =
      S.projectedUnitValuation (u 1) * n746359 S.projectedUnitValuation u →
      pp D S.projectedUnitValuation u i j ≤ max (o153732 D S.projectedUnitValuation u)
          (pairMaxRatio S.projectedUnitValuation u * Q ^ 7) := by
    intro i j h
    rw [hIdem i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (hBlockDiffLe i j) 7) _)
  have hbound : ∀ i j, pp D S.projectedUnitValuation u i j ≤ max (o153732 D S.projectedUnitValuation u)
      (pairMaxRatio S.projectedUnitValuation u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact hVal23Eq
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact hVal23Eq)
      | exact hbc _ _ (by simp only [hPair2, hu2, hu3, mul_comm])
  have hMaxLeDeg : f670928 D S.projectedUnitValuation u ≤ pairMaxRatio S.projectedUnitValuation u * Q ^ 7 := by
    have h' : f670928 D S.projectedUnitValuation u ≤ max (o153732 D S.projectedUnitValuation u)
        (pairMaxRatio S.projectedUnitValuation u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have hDegSqLe : pairMaxRatio S.projectedUnitValuation u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' hValueOne.le hValueOne.le
  have hXPowLt : x ^ 7 < f670928 D S.projectedUnitValuation u := by
    by_contra h; rw [not_lt] at h
    have hPair01Eq2 : pp D S.projectedUnitValuation u 0 1 = pairMaxRatio S.projectedUnitValuation u ^ 2 * x ^ 7 := by
      rw [hx, hpp, hPair2, hFourK, div_pow, ← sq, mul_div_right_comm]
    have : pairMaxRatio S.projectedUnitValuation u ^ 2 * f670928 D S.projectedUnitValuation u ≤ o153732 D S.projectedUnitValuation u :=
      (mul_le_mul_right h _).trans (hPair01Eq2 ▸ le_max_left _ _)
    exact absurd hT1 (not_lt.mpr this)
  have hYSevenBound : y ^ 7 < f670928 D S.projectedUnitValuation u := by
    have hPair23Eq : pp D S.projectedUnitValuation u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 hNBound), one_mul]
    calc y ^ 7 = pp D S.projectedUnitValuation u 2 3 := hPair23Eq.symm
      _ ≤ o153732 D S.projectedUnitValuation u := le_max_right _ _
      _ < pairMaxRatio S.projectedUnitValuation u ^ 2 * f670928 D S.projectedUnitValuation u := hT1
      _ ≤ f670928 D S.projectedUnitValuation u := mul_le_of_le_one_left' hDegSqLe
  have hDegMulLe : pairMaxRatio S.projectedUnitValuation u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' hValueOne.le
  have hMaxXYLt : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (hMaxLeDeg.trans (hDegMulLe.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr hXPowLt)
    · exact absurd (hMaxLeDeg.trans (hDegMulLe.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr hYSevenBound)
  have hQ2 : Q = m := max_eq_left hMaxXYLt.le
  have hPair13Eq : pp D S.projectedUnitValuation u 1 3 = pairMaxRatio S.projectedUnitValuation u * m ^ 7 := hIdem 1 3 (by rw [hu3])
  have hep : f670928 D S.projectedUnitValuation u = pp D S.projectedUnitValuation u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [hPair13Eq, ← hQ2]; exact hMaxLeDeg
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt hMaxXYLt
  · rw [hRadius, hep, hPair13Eq, map_pow, map_mul, map_pow, map_pow, map_div₀, hPAux3, hu3, ← hFourK, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem cancel_factor_over_square (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem rearrange_seventh_and_square_powers (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem fourteenth_pow_le_ratio_pow_seven (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (hUpper2 : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' hUpper2 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := rearrange_seventh_and_square_powers o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem log_deriv_ratio_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    logDeriv2 D (a / c) = logDeriv2 D (a / b) + logDeriv2 D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold logDeriv2
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem witness_le_of_no_pair_cancellation (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u)
    (hPair2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1)) (hU0Lt : S.projectedUnitValuation (u 0) <
        n746359 S.projectedUnitValuation u)
    (hres : ∀ c : K, ¬ S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((logDeriv2 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ pairingGrowth D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    base_witness_of_nonconstant_residue hL u hu S q0 q hB hF0 hF hLow4 hnn hPair2 hU0Lt hres
  rw [(strict_gap_transfers_to_directions hL u hu S q0 q hB hF0 hF hnn d).1]
  have hNonzero := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hLt03 : S.w d (u 0) < S.w d (u 3) := dir_lt_of_base_lt S d _ _ (by rw [h3]; exact hU0Lt)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    dir_lt_of_base_lt S d _ _ (by rw [h3, ← hPair2]; exact hU0Lt)
  have hNondeg9 : S.w d (u 0) < S.w d (u 2) := dir_lt_of_base_lt S d _ _ (by rw [h2]; exact hU0Lt)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    dir_lt_of_base_lt S d _ _ (by rw [h2, ← hPair2]; exact hU0Lt)
  have hSqrtM : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have hAuxBound2 : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [hSqrtM]; exact max_lt hLt03 h13
  have hSqrtLe4 : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [hSqrtM]; exact max_lt hNondeg9 h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact hAuxBound2.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact hSqrtLe4.ne h'
  have hA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact hLt03.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNonzero 3)
  have hBlockEq4 : S.w d (logDeriv2 D (u 0 / u 3)) = S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [log_deriv_ratio_add D (u 0) (u 1) (u 3) (hNonzero 0) (hNonzero 1) (hNonzero 3)]
    exact (S.w d).map_add_eq_of_lt_right (dir_lt_of_base_lt S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (logDeriv2 D (u i / u 3)) = S.w d (logDeriv2 D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [hSqrtM, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [hSqrtM, max_eq_left h.le], hBlockEq4⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (logDeriv2 D (u 1 / u 3)) ^ 7 ≤
      f670928 D (S.w d) u := by
    obtain ⟨i, hi1, hDivUpper⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ f670928 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← cancel_factor_over_square _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, hDivUpper, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have hDegScaleNe : pairMaxRatio (S.w d) u ≠ 0 := by
    unfold pairMaxRatio
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have hFourK : pairMaxRatio (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold pairMaxRatio
    rw [hA, ← hSqrtM]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [ArithmeticCore.DiophantineExamples.localValuationBound]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact fourteenth_pow_le_ratio_pow_seven _ _ _ _ hDegScaleNe hep hFourK

theorem mul_lt_mul_left_of_ne_zero2 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem lt_of_mul_lt_mul_right4 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem sq_lt_sq_of_lt2 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (mul_lt_mul_left_of_ne_zero2 hb h)

theorem inv_mk2 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [mk_mul_mk2, one_eq_mk_zero]; congr 1 <;> ring)

theorem dim_lt_of_lt_of_order_eq5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (reduction_main2 : secondaryOrder a =
    secondaryOrder b) :
    size2 a < size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk b hb
  simp only [valuationOrder_mk, neg_inj] at reduction_main2
  subst reduction_main2
  simp only [dim_mk]
  by_contra hc
  push Not at hc
  exact absurd ((mk_le_mk_iff6 y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem triple_form_comm2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : quadraticSymbol D δ q x y = quadraticSymbol D δ q y x := by
  simp only [quadraticSymbol, halfSymbol, symbol]; ring

theorem log_deriv_neg2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  simp only [logDeriv2, map_neg, neg_div_neg_eq]

theorem log_deriv_mul6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  simp only [logDeriv2, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem half_symbol_eq_log_deriv_diff {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    halfSymbol D δ x y = δ x / (2 * x) * logDeriv2 D y - δ y / (2 * y) * logDeriv2 D x := by
  simp only [halfSymbol, symbol, logDeriv2]; field_simp

theorem path_approx_map_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : IsApproximateDerivation2 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem path_approx_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : IsApproximateDerivation2 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem path_approx_neg_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := path_approx_map_zero ha
  have h1 := path_approx_one_le_two ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem path_approx_add_one_error_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsApproximateDerivation2 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (path_approx_one_le_two ha)

theorem half_log_mul_error_le_one {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem triple_form_value_near_opposites {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hLocal34 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (quadraticSymbol D δ q (x * z) y - quadraticSymbol D δ q x y - quadraticSymbol D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (quadraticSymbol D δ q (-1) y - logDeriv2 D y ^ 2) ≤ w 2 * w (logDeriv2 D y) ^ 2 ∧
      w (quadraticSymbol D δ q y y - logDeriv2 D y ^ 2) ≤ w 2 * w (logDeriv2 D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * quadraticSymbol D δ q x (1 + y) - y ^ 2 * quadraticSymbol D δ q x y -
          y * logDeriv2 D x * (logDeriv2 D y - logDeriv2 D x)) ≤
          w 2 * max (w (halfSymbol D δ x (1 + y))) (w (logDeriv2 D x)) * w (logDeriv2 D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (hLower : w h < 1)
    (hOneAddEq : w (1 + h) = 1) (hla : logDeriv2 D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (logDeriv2 D U) < w h * w (logDeriv2 D U) ^ 2)
    (hBoundD : w (D h) ^ 2 < w h * w (logDeriv2 D U) ^ 2)
    (hneg : w h * w (halfSymbol D δ U (h * -U)) ^ 2 < w (logDeriv2 D U) ^ 2) :
    w (quadraticSymbol D δ q (-U) (U * (1 + h))) = w h * w (logDeriv2 D U) ^ 2 := by
  have hHtBound : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hBlockNe : w (logDeriv2 D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have hOneAddNe2 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hOneAddEq; exact zero_ne_one hOneAddEq
  have hOpenNoetherian : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hHLe6 : w h ≤ 1 := hLower.le
  have hWeightAux4 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hLogTwo3 : w h * w (logDeriv2 D U) ^ 2 ≤ w (logDeriv2 D U) ^ 2 := mul_le_of_le_one_left' hHLe6
  have hDEstimate2 : w (D h) ≤ w (logDeriv2 D U) :=
    (lt_of_pow_lt_pow_left' 2 (hBoundD.trans_le hLogTwo3)).le
  have hTwoPow4 : w 2 * w (logDeriv2 D U) ^ 2 < w h * w (logDeriv2 D U) ^ 2 := by
    have := mul_lt_mul_left_of_ne_zero2 (pow_ne_zero 2 hBlockNe) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have hHeightBound3 : w h ^ 2 * w (logDeriv2 D U) ^ 2 < w h * w (logDeriv2 D U) ^ 2 := by
    have := mul_lt_mul_left_of_ne_zero2 (mul_ne_zero hHtBound (pow_ne_zero 2 hBlockNe)) hLower
    rw [mul_one] at this
    calc w h ^ 2 * w (logDeriv2 D U) ^ 2 = w h * w (logDeriv2 D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * halfSymbol D δ U (h * -U)) < w (logDeriv2 D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (halfSymbol D δ U (h * -U)) ^ 2 = w h * (w h * w (halfSymbol D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (halfSymbol D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' hHLe6
      _ < _ := hneg
  have hA7 : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact path_approx_neg_one_le_two hap
  have eA := half_log_mul_error_le_one hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := half_log_mul_error_le_one hap h2 hh hOpenNoetherian
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, hcBound3⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have hOneBound : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ hA7 eA
  have hC2Le3 : w c2 ≤ 1 := by rw [hcBound3]; exact Valuation.map_add_le _ hOneBound eB
  have hE5 : h * halfSymbol D δ (-U) h - h * halfSymbol D δ U (h * -U) = c1 * D h + h * c2 * logDeriv2 D U := by
    rw [hcBound3, hc1, half_symbol_eq_log_deriv_diff D δ h2 hOpenNoetherian hh,
        half_symbol_eq_log_deriv_diff D δ h2 hU (mul_ne_zero hh hOpenNoetherian),
      log_deriv_mul6 D hh hOpenNoetherian, log_deriv_neg2]
    simp only [logDeriv2]
    field_simp
    ring
  have hM : w (h * halfSymbol D δ (-U) h - h * halfSymbol D δ U (h * -U)) ≤ max (w (D h)) (w h * w (logDeriv2 D U)) := by
    rw [hE5]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' hOneBound).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (logDeriv2 D U) = w c2 * (w h * w (logDeriv2 D U)) := by ac_rfl
        _ ≤ w h * w (logDeriv2 D U) := mul_le_of_le_one_left' hC2Le3
  have hBaseEq : max (w (D h)) (w h * w (logDeriv2 D U)) ≤ w (logDeriv2 D U) :=
    max_le hDEstimate2 (mul_le_of_le_one_left' hHLe6)
  have hM2 : max (w (D h)) (w h * w (logDeriv2 D U)) ^ 2 < w h * w (logDeriv2 D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (logDeriv2 D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact hHeightBound3
    · rw [max_eq_left hc]; exact hBoundD
  have hT : w (h * halfSymbol D δ (-U) h) ≤ w (logDeriv2 D U) := by
    have e : h * halfSymbol D δ (-U) h =
        (h * halfSymbol D δ (-U) h - h * halfSymbol D δ U (h * -U)) + h * halfSymbol D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans hBaseEq) hj.le
  have hUpperBound : w ((h * halfSymbol D δ (-U) h) ^ 2) < w h * w (logDeriv2 D U) ^ 2 := by
    have e : (h * halfSymbol D δ (-U) h) ^ 2 = (h * halfSymbol D δ U (h * -U)) ^ 2 +
        (2 * (h * halfSymbol D δ U (h * -U)) * (h * halfSymbol D δ (-U) h - h * halfSymbol D δ U (h * -U)) +
          (h * halfSymbol D δ (-U) h - h * halfSymbol D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := mul_lt_mul_left_of_ne_zero2 hHtBound hneg
      calc w h ^ 2 * w (halfSymbol D δ U (h * -U)) ^ 2 = w h * (w h * w (halfSymbol D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * halfSymbol D δ U (h * -U))),
          Valuation.map_mul w 2 (h * halfSymbol D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ hTwoPow4
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans hBaseEq)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have hRewrite6 : (1 + h) * halfSymbol D δ (-U) (1 + h) - h * halfSymbol D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * logDeriv2 D U := by
    rw [half_symbol_eq_log_deriv_diff D δ h2 hOpenNoetherian hOneAddNe2,
        half_symbol_eq_log_deriv_diff D δ h2 hOpenNoetherian hh, log_deriv_neg2]
    simp only [logDeriv2, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (halfSymbol D δ (-U) (1 + h)) ≤ w (logDeriv2 D U) := by
    have hd : w ((1 + h) * halfSymbol D δ (-U) (1 + h) - h * halfSymbol D δ (-U) h) ≤ w (logDeriv2 D U) := by
      rw [hRewrite6, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr hWeightAux4)]
      exact path_approx_add_one_error_le_two hap h hHLe6
    have e : (1 + h) * halfSymbol D δ (-U) (1 + h) =
        ((1 + h) * halfSymbol D δ (-U) (1 + h) - h * halfSymbol D δ (-U) h) + h * halfSymbol D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, hOneAddEq, one_mul] at this
  have hApprox11 : w (halfSymbol D δ U (-U)) ≤ w (logDeriv2 D U) := by
    have e : halfSymbol D δ U (-U) = -(c1 * logDeriv2 D U) := by
      rw [hc1, half_symbol_eq_log_deriv_diff D δ h2 hU hOpenNoetherian, log_deriv_neg2]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' hOneBound
  have hom1 : logDeriv2 D (-1 : F) = 0 := by simp [logDeriv2]
  have hbAux4 : w (halfSymbol D δ (-1) U) ≤ w (logDeriv2 D U) := by
    rw [half_symbol_eq_log_deriv_diff D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' hA7
  have hWitness2 : halfSymbol D δ U U = 0 := by simp [halfSymbol, symbol]
  have hJAux2 : w (halfSymbol D δ (1 + h) (-U)) ≤ w (logDeriv2 D U) := by
    have e : halfSymbol D δ (1 + h) (-U) = -halfSymbol D δ (-U) (1 + h) := by simp only [halfSymbol, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have hBlockLe : w (logDeriv2 D (1 + h)) ≤ w (logDeriv2 D U) := by
    rw [logDeriv2, map_div₀, hOneAddEq, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact hDEstimate2
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (logDeriv2 D U) := by
    simp only [size, log_deriv_neg2]
    exact max_le (max_le hApprox11 (max_le le_rfl le_rfl)) (max_le hJAux2 (max_le hBlockLe le_rfl))
  have hSqrtLe4 : max (size D w δ (-1) U) (size D w δ U U) ≤ w (logDeriv2 D U) := by
    simp only [size, hom1, hWitness2, map_zero]
    exact max_le (max_le hbAux4 (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (logDeriv2 D U) → w 2 * m ^ 2 < w h * w (logDeriv2 D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) hTwoPow4
  have NoBadSubdatum := (hLocal34 U (-U) (1 + h) hU hOpenNoetherian hOneAddNe2).1
  have SubdatumPullback := (hLocal34 (-1) U U hm1 hU hU).1
  have L2 := (hLocal34 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have hCoordBounds := (hLocal34 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have LocalUniformization := (hLocal34 (-U) h 1 hOpenNoetherian hh one_ne_zero).2.2.2 hHLe6 hOneAddEq
  rw [log_deriv_neg2] at LocalUniformization
  have firstStandardForm : (1 + h) ^ 2 * quadraticSymbol D δ q (-U) (U * (1 + h)) + h * logDeriv2 D U ^ 2 =
      (h * halfSymbol D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((quadraticSymbol D δ q (U * (1 + h)) (-U) - quadraticSymbol D δ q U (-U) - quadraticSymbol D δ q (1 + h) (-U)) +
          (quadraticSymbol D δ q (-1 * U) U - quadraticSymbol D δ q (-1) U - quadraticSymbol D δ q U U) +
          (quadraticSymbol D δ q (-1) U - logDeriv2 D U ^ 2) + (quadraticSymbol D δ q U U - logDeriv2 D U ^ 2) + 2 * logDeriv2 D U ^ 2) +
        ((1 + h) ^ 2 * quadraticSymbol D δ q (-U) (1 + h) - h ^ 2 * quadraticSymbol D δ q (-U) h -
          h * logDeriv2 D U * (logDeriv2 D h - logDeriv2 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * logDeriv2 D U ^ 2 + h * logDeriv2 D U * D h + logDeriv2 D U * D h) := by
    have hAgreement2 : quadraticSymbol D δ q (U * (1 + h)) (-U) = quadraticSymbol D δ q (-U) (U * (1 + h)) :=
      triple_form_comm2 D δ q _ _
    have finalCost : quadraticSymbol D δ q U (-U) = quadraticSymbol D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact triple_form_comm2 D δ q _ _
    have cc : quadraticSymbol D δ q (1 + h) (-U) = quadraticSymbol D δ q (-U) (1 + h) :=
      triple_form_comm2 D δ q _ _
    have cF : quadraticSymbol D δ q (-U) h = halfSymbol D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * logDeriv2 D h ^ 2 +
        q h / h ^ 2 * logDeriv2 D U ^ 2 + logDeriv2 D U * logDeriv2 D h := by
      rw [quadraticSymbol, log_deriv_neg2]
    rw [hAgreement2, finalCost, cc, cF]
    simp only [logDeriv2]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((quadraticSymbol D δ q (U * (1 + h)) (-U) - quadraticSymbol D δ q U (-U) - quadraticSymbol D δ q (1 + h) (-U)) +
          (quadraticSymbol D δ q (-1 * U) U - quadraticSymbol D δ q (-1) U - quadraticSymbol D δ q U U) +
          (quadraticSymbol D δ q (-1) U - logDeriv2 D U ^ 2) + (quadraticSymbol D δ q U U - logDeriv2 D U ^ 2) + 2 * logDeriv2 D U ^ 2) +
        ((1 + h) ^ 2 * quadraticSymbol D δ q (-U) (1 + h) - h ^ 2 * quadraticSymbol D δ q (-U) h -
          h * logDeriv2 D U * (logDeriv2 D h - logDeriv2 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * logDeriv2 D U ^ 2 + h * logDeriv2 D U * D h + logDeriv2 D U * D h) <
      w h * w (logDeriv2 D U) ^ 2 := by
    have hb := hsq (w (logDeriv2 D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, hOneAddEq, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact NoBadSubdatum.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact SubdatumPullback.trans (mul_le_mul_right (pow_le_pow_left' hSqrtLe4 2) _)
      · exact L2
      · exact hCoordBounds
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (LocalUniformization.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hBoundD
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hOpenNoetherian)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact hHeightBound3
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' hHLe6) _
    · rw [map_mul, mul_comm (w (logDeriv2 D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * quadraticSymbol D δ q (-U) (U * (1 + h))) = w h * w (logDeriv2 D U) ^ 2 := by
    have e : (1 + h) ^ 2 * quadraticSymbol D δ q (-U) (U * (1 + h)) = -(h * logDeriv2 D U ^ 2) +
        ((h * halfSymbol D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((quadraticSymbol D δ q (U * (1 + h)) (-U) - quadraticSymbol D δ q U (-U) - quadraticSymbol D δ q (1 + h) (-U)) +
          (quadraticSymbol D δ q (-1 * U) U - quadraticSymbol D δ q (-1) U - quadraticSymbol D δ q U U) +
          (quadraticSymbol D δ q (-1) U - logDeriv2 D U ^ 2) + (quadraticSymbol D δ q U U - logDeriv2 D U ^ 2) + 2 * logDeriv2 D U ^ 2) +
        ((1 + h) ^ 2 * quadraticSymbol D δ q (-U) (1 + h) - h ^ 2 * quadraticSymbol D δ q (-U) h -
          h * logDeriv2 D U * (logDeriv2 D h - logDeriv2 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * logDeriv2 D U ^ 2 + h * logDeriv2 D U * D h + logDeriv2 D U * D h)) := by
      linear_combination firstStandardForm
    have hLogAux : w (-(h * logDeriv2 D U ^ 2)) = w h * w (logDeriv2 D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hLogAux]; exact Valuation.map_add_lt _ hUpperBound hR),
      hLogAux]
  rwa [map_mul, Valuation.map_pow, hOneAddEq, one_pow, one_mul] at hlead

theorem half_symbol_lower_of_cancellation (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u)
    (hPair2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1)) (hU0Lt : S.projectedUnitValuation (u 0) <
        n746359 S.projectedUnitValuation u)
    (hres : ∀ c : K, ¬ S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, hThreeBound, hHalf3, hSpecAux2, -, hXR⟩ :=
    base_witness_of_nonconstant_residue hL u hu S q0 q hB hF0 hF hLow4 hnn hPair2 hU0Lt hres
  have hNonzero := hu.ne
  have hAlg := hL.1
  have huAux4 := hNonzero 0
  have huOne2 := hNonzero 1
  have hU3Ne := hNonzero 3
  have hw0 : ∀ i, S.projectedUnitValuation (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hb01 : S.projectedUnitValuation (u 0 + u 1) = S.projectedUnitValuation (u 1) := by
    have h1 : S.projectedUnitValuation (u 0 / u 1) = 1 := by rw [map_div₀, hPair2, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.projectedUnitValuation (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.projectedUnitValuation (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (hNonzero 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have hU1LtU2 : S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 2) := by rw [← hPair2, hHalf3]; exact hU0Lt
  have hU0LtU2 : S.projectedUnitValuation (u 0) < S.projectedUnitValuation (u 2) := by rw [hHalf3]; exact hU0Lt
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have hLambdaAux5 : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hSpecAux2)
  have hla : logDeriv2 D (u 1 / u 3) ≠ 0 := fun e => hLambdaAux5 (by rw [e, map_zero])
  have hRewrite2 : n746359 S.projectedUnitValuation (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = n746359 S.projectedUnitValuation u := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.projectedUnitValuation ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have hSwapSpec2 : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (auxiliaryExpression D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i hRewrite12 => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := hRewrite12
      fin_cases i
      · change S.projectedUnitValuation (u 2 + u 1) < S.projectedUnitValuation (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ hU1LtU2] at hN1
        exact absurd hN1 (not_lt.mpr hU1LtU2.le)
      · change S.projectedUnitValuation (u 2 + u 0) < S.projectedUnitValuation (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ hU0LtU2] at hN1
        exact absurd hN1 (not_lt.mpr hU0LtU2.le)
      · change S.projectedUnitValuation (u 2 + u 3) < S.projectedUnitValuation (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.projectedUnitValuation (u 2) = _
      rw [hRewrite2]; exact hHalf3
  have hSwapApplied := hLow4 (Equiv.swap (0 : Fin 4) 2) _ hSwapSpec2
  have hLogHeightEq4 : auxiliaryExpression D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      quadraticSymbol D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have coe_generator_eval_eq_aeval : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, nu2, hLogHeightEq4, coe_generator_eval_eq_aeval] at hSwapApplied
  simp only [Function.comp_apply] at hSwapApplied
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at hSwapApplied
  simp only [map_pow, map_mul, map_div₀, hPair2, hb01, hThreeBound, hHalf3] at hSwapApplied
  have hHNonneg : S.projectedUnitValuation (quadraticSymbol D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) <
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : n746359 S.projectedUnitValuation u ≠ 0 := by rw [← hHalf3]; exact hw0 2
    have hNonzero16 : S.projectedUnitValuation (quadraticSymbol D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 hLambdaAux5)) hc)
    obtain ⟨xa, haAux7, hFactorEq2⟩ := exists_eq_mk _ (hw0 1)
    obtain ⟨stageCost, hFirstCoord2, hIdentity5⟩ := exists_eq_mk _ hnA
    obtain ⟨xl, kl, el⟩ := exists_eq_mk _ hLambdaAux5
    obtain ⟨xH, hSecondCoord, hMapEq13⟩ := exists_eq_mk _ hNonzero16
    rw [hFactorEq2, hIdentity5, el, hMapEq13] at hSwapApplied
    rw [el, hMapEq13] at hc
    simp only [div_eq_mul_inv, inv_mk2, mk_mul_mk2, mk_pow2] at hSwapApplied hc
    rw [← not_le, mk_le_mk_iff6] at hSwapApplied
    rw [mk_le_mk_iff6] at hc
    apply hSwapApplied
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, hcBound3⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNonzero 1)) (hNonzero 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNonzero 0)) (hNonzero 3)
  have hn := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hom_mat : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by rw [neg_div, log_deriv_neg2]
  have hBlockIdentity2 : logDeriv2 D (-u 0 / u 3) = logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, log_deriv_mul6 D hg hn, hom_mat]
  have hBlockNegLe : S.projectedUnitValuation (logDeriv2 D (-u 0 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    rw [hBlockIdentity2]; exact Valuation.map_add_le _ le_rfl hSpecAux2.le
  have hqPos2 : ∀ x : F, x ≠ 0 → S.projectedUnitValuation (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have hRankLe7 : S.projectedUnitValuation (halfSymbol D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have hRest : S.projectedUnitValuation (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * logDeriv2 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * logDeriv2 D (-u 1 / u 3) ^ 2 +
        logDeriv2 D (-u 1 / u 3) * logDeriv2 D (-u 0 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (hqPos2 _ hg)).trans (pow_le_pow_left' hBlockNegLe 2)
      · rw [map_mul, Valuation.map_pow, hom_mat]
        exact mul_le_of_le_one_left' (hqPos2 _ hV)
      · rw [map_mul, hom_mat, pow_two]
        exact mul_le_mul_right hBlockNegLe _
    have hsq := sq_lt_sq_of_lt2 hc
    have e : quadraticSymbol D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        halfSymbol D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * logDeriv2 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * logDeriv2 D (-u 1 / u 3) ^ 2 +
        logDeriv2 D (-u 1 / u 3) * logDeriv2 D (-u 0 / u 3)) := by rw [quadraticSymbol]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt hRest hsq), Valuation.map_pow] at hHNonneg
    exact absurd hHNonneg (not_lt.mpr hsq.le)
  have hPlace := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have hAtomCount2 : size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    unfold size; rw [hom_mat]; exact max_le hRankLe7 (max_le le_rfl hBlockNegLe)
  have hYNonneg : S.projectedUnitValuation (quadraticSymbol D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    have e : quadraticSymbol D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (quadraticSymbol D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          quadraticSymbol D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        quadraticSymbol D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt hPlace ?_) hHNonneg
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hAtomCount2 2) _) ?_
    have := mul_lt_mul_left_of_ne_zero2 (pow_ne_zero 2 hLambdaAux5) (base_valuation_two_lt_one_and_dim_neg S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have hSum01Ne : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hhNonneg2 : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr hSum01Ne) (hNonzero 1)
  have huAux6 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (hNonzero 1)]
  have hOneLeWidth : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNonzero 1)
  have hHtBound : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, huAux6, Valuation.map_neg]
  have hLower : S.w d h < 1 := lt_of_mul_lt_mul_right4 (by rw [hHtBound, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have hOneAddEq : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, huAux6]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ hOneLeWidth (this.trans (one_mul _).symm)
  have hDimH : size2 (S.w d h) = 0 := by
    rw [S.size]
    have : S.projectedUnitValuation h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, dim_one2]
  have hTwoNe2 : (2 : F) ≠ 0 := by
    intro e; have := (base_valuation_two_lt_one_and_dim_neg S).2; rw [e, map_zero] at this; simp [size2] at this
  have h2h : S.w d 2 < S.w d h := by
    apply lt_of_dim_lt2 ((Valuation.ne_zero_iff _).mpr hhNonneg2)
    rw [hDimH, S.size]; exact (base_valuation_two_lt_one_and_dim_neg S).2
  have hDEstimate : D h = -(logDeriv2 D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, logDeriv2, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self hOneLeWidth]
  have hwMem : S.w d (D h) = S.w d (logDeriv2 D (u 0 / u 1)) := by
    rw [hDEstimate, Valuation.map_neg, map_mul, hwq, mul_one]
  have hLaVal : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have hHNe : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hhNonneg2
  have hnl : logDeriv2 D (u 0 / u 1) ≠ 0 →
      size2 (S.w d (logDeriv2 D (u 0 / u 1))) < size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
    intro hnNonneg
    rw [S.size, S.size]
    exact dim_lt_of_lt_of_order_eq5 ((Valuation.ne_zero_iff _).mpr hnNonneg) hLambdaAux5 hSpecAux2
      (by rw [S.real2, S.real2])
  have hD1 : S.w d (D h) * S.w d (logDeriv2 D (u 1 / u 3)) <
      S.w d h * S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    rw [hwMem]
    by_cases hnNonneg : logDeriv2 D (u 0 / u 1) = 0
    · rw [hnNonneg, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero hHNe (pow_ne_zero 2 hLaVal))
    · apply lt_of_dim_lt2 (mul_ne_zero hHNe (pow_ne_zero 2 hLaVal))
      rw [dim_mul24 ((Valuation.ne_zero_iff _).mpr hnNonneg) hLaVal, dim_mul24 hHNe (pow_ne_zero 2 hLaVal),
        dim_pow hLaVal, hDimH]
      have := hnl hnNonneg; push_cast; linarith
  have hBoundD : S.w d (D h) ^ 2 < S.w d h * S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    rw [hwMem]
    by_cases hnNonneg : logDeriv2 D (u 0 / u 1) = 0
    · rw [hnNonneg, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero hHNe (pow_ne_zero 2 hLaVal))
    · apply lt_of_dim_lt2 (mul_ne_zero hHNe (pow_ne_zero 2 hLaVal))
      rw [dim_pow ((Valuation.ne_zero_iff _).mpr hnNonneg), dim_mul24 hHNe (pow_ne_zero 2 hLaVal),
        dim_pow hLaVal, hDimH]
      have := hnl hnNonneg; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (halfSymbol D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    apply lt_of_mul_lt_mul_right4 (c := S.w d (u 1))
    calc S.w d h * S.w d (halfSymbol D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (halfSymbol D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← hHtBound]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have hKey5 := triple_form_value_near_opposites (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (valuation_two_lt_one S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (hNonzero 1) (hNonzero 3)) hhNonneg2 hTwoNe2 hLower hOneAddEq hla h2h hD1 hBoundD hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have hEq9 : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, hEq9] at hKey5
  have hNeBot3 : S.w d h * S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero hHNe (pow_ne_zero 2 hLaVal)
  have hY : quadraticSymbol D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at hKey5; exact hNeBot3 hKey5.symm
  have hlt := dim_lt_of_lt_of_order_eq5 ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 hLambdaAux5) hYNonneg
    (by rw [← Valuation.map_pow, S.real2, S.real2])
  have hDimEq14 := congrArg size2 hKey5
  rw [dim_mul24 hHNe (pow_ne_zero 2 hLaVal), hDimH, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at hDimEq14
  linarith

theorem mk_div_mk2 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem fourteenth_pow_le_six_eight_product (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (hAux : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have hIndexJ : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using hAux) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, haAux7, rfl⟩ := exists_eq_mk a ha
        obtain ⟨hUpper19, hPowMem, rfl⟩ := exists_eq_mk N hN
        obtain ⟨xInO, hValuationMem, rfl⟩ := exists_eq_mk O hO
        obtain ⟨stageCost, hFirstCoord2, rfl⟩ := exists_eq_mk b hb
        obtain ⟨hXJ, hCancel, rfl⟩ := exists_eq_mk J hIndexJ
        simp only [mk_mul_mk2, mk_div_mk2, mk_pow2] at hAux ⊢
        rw [mk_le_mk_iff6] at hAux ⊢
        push_cast at hAux ⊢
        rcases hAux with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem witness_le_of_half_symbol_lower (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u) (hnn : o153732 D S.projectedUnitValuation u <
        f670928 D S.projectedUnitValuation u)
    (hPair2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1)) (hU0Lt : S.projectedUnitValuation (u 0) <
        n746359 S.projectedUnitValuation u)
    (hres : ∀ c : K, ¬ S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (hAux : S.w d (u 1) * S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((logDeriv2 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ pairingGrowth D (S.w d) (S.δ d) u := by
  obtain ⟨hRadius, hMinLtMax, -⟩ := strict_gap_transfers_to_directions hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := base_witness_of_nonconstant_residue hL u hu S q0 q hB hF0 hF hLow4 hnn hPair2 hU0Lt hres
  have hU1LtU3 : S.w d (u 1) < S.w d (u 3) :=
    dir_lt_of_base_lt S d _ _ (by rw [← hPair2, h3]; exact hU0Lt)
  have hU0EqU1 : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have hU2EqU3 : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans hU1LtU3
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold n746359; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [hU0EqU1, hU2EqU3, hU1LtU3.le]
    · unfold n746359; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hFourK : pairMaxRatio (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold pairMaxRatio; rw [hnA, hU0EqU1, hU2EqU3, max_self, max_self, min_eq_left hU1LtU3.le]
  have hep : pp D (S.w d) u 1 3 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (logDeriv2 D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      f670928 D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have hApprox4 : LocalConfiguration D (S.w d) u := ⟨hMinLtMax, hd, hd.trans hU1LtU3⟩
  have hjs : symbolOrMinorSize D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold symbolOrMinorSize; rw [ite_cond_eq_true _ _ (eq_true hApprox4), scaledPairSumHalfSymbol, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, hU0EqU1, hU2EqU3]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [hRadius]; unfold localValuationBound
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact fourteenth_pow_le_six_eight_product (S.w d (u 1)) (S.w d (u 3)) (S.w d (logDeriv2 D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb hAux hFourK hpp hjs

end local_to_strict_pairing_gap_case

theorem local_to_strict_pairing_gap_case : LocalToStrictPairingGapCase := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF hLow4 hnn
  have hLocal4 := hL.2.1
  have h0 : S.projectedUnitValuation 2 < 1 := (local_to_strict_pairing_gap_case.base_valuation_two_lt_one_and_dim_neg S).1
  have hS0 := hLocal4 K F D u hu S.projectedUnitValuation S.δ0 q0 h0 S.alpha_grade_zero_projection hF0
  have hcont : ∀ d, size2 (pairingGrowth D (S.w d) (S.δ d) u) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.projectedUnitValuation X = pairingGrowth D S.projectedUnitValuation S.δ0 u ∧
      ∀ d, S.w d X ≤ pairingGrowth D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, hXZero, hdStep⟩
    exact (local_to_strict_pairing_gap_case.sub_of_dominated_dim_eq u S X hS0.1 hXZero hcont hdStep).1
  have hReduction33 : ∀ v : Fin 4 → F, NondegenerateSolution D v → ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 v →
      o153732 D S.projectedUnitValuation v < f670928 D S.projectedUnitValuation v →
      S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1) → S.projectedUnitValuation (v 0) <
          n746359 S.projectedUnitValuation v →
      (∀ c : K, ¬ S.projectedUnitValuation (v 0 / v 1 - algebraMap K F c) < 1) →
      S.projectedUnitValuation ((logDeriv2 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) =
          pairingGrowth D S.projectedUnitValuation S.δ0 v ∧
      ∀ d, S.w d ((logDeriv2 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        pairingGrowth D (S.w d) (S.δ d) v := by
    intro v hWitness hlv hNormV hPair2 hU0Lt hres
    refine ⟨(local_to_strict_pairing_gap_case.base_witness_of_nonconstant_residue hL v hWitness S q0 q hB hF0
        hF hlv hNormV hPair2 hU0Lt hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact local_to_strict_pairing_gap_case.witness_le_of_half_symbol_lower hL v hWitness S q0 q hB hF0 hF
        hlv hNormV hPair2 hU0Lt hres d hd
        (local_to_strict_pairing_gap_case.half_symbol_lower_of_cancellation hL v hWitness S q0 q hB hF0 hF hlv
            hNormV hPair2 hU0Lt hres d hd)
    · exact local_to_strict_pairing_gap_case.witness_le_of_no_pair_cancellation hL v hWitness S q0 q hB hF0
        hF hlv hNormV hPair2 hU0Lt hres d hd
  have hCont5 : ∀ v : Fin 4 → F, NondegenerateSolution D v → ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 v →
      o153732 D S.projectedUnitValuation v < f670928 D S.projectedUnitValuation v →
      ¬ LocalConfiguration D S.projectedUnitValuation v → max (S.projectedUnitValuation (v 0))
          (S.projectedUnitValuation (v 1)) < n746359 S.projectedUnitValuation v →
      ∃ X : F, S.projectedUnitValuation X = pairingGrowth D S.projectedUnitValuation S.δ0 v ∧
          ∀ d, S.w d X ≤ pairingGrowth D (S.w d) (S.δ d) v := by
    intro v hWitness hlv hNormV hN h12
    by_cases hb : S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1) ∧
        S.projectedUnitValuation (v 0) < n746359 S.projectedUnitValuation v ∧
        ∀ c : K, ¬ S.projectedUnitValuation (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, hReduction33 v hWitness hlv hNormV hb.1 hb.2.1 hb.2.2⟩
    · exact local_to_strict_pairing_gap_case.exists_witness_of_small_regular_pair hL v hWitness S q0 q hB hF0 hF hlv hNormV hN h12 hb
  refine ⟨?_, fun hfl hPair2 hU0Lt hres d => ?_⟩
  · by_cases hN : LocalConfiguration D S.projectedUnitValuation u
    · exact hfin (local_to_strict_pairing_gap_case.exists_radius_witness_of_controlled hL u hu S q0 q hB hF0 hF hLow4 hnn hN)
    rcases local_to_strict_pairing_gap_case.small_pair_of_not_controlled hL u hu S q0 q hB hF0 hF hLow4 hnn hN with h12 | hThreeLtFour
    · exact hfin (hCont5 u hu hLow4 hnn hN h12)
    obtain ⟨hLogNonneg16, hSigmaAux15⟩ := local_to_strict_pairing_gap_case.swap_pairs_preserves_gap_data hL u hu S q0 hF0
    have hSwapPerm := local_to_strict_pairing_gap_case.matchedBasic_comp_perm12 hu (Equiv.swap (0 : Fin 4) 2 *
        Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := hSigmaAux15 S.projectedUnitValuation
    obtain ⟨X, hXZero, hdStep⟩ := hCont5 _ hSwapPerm (hLogNonneg16 hLow4) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact hThreeLtFour)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [hXZero]; exact hS0.2.1 _
    · have hd := (hLocal4 K F D u hu (S.w d) (S.δ d) (q d) (local_to_strict_pairing_gap_case.valuation_two_lt_one S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact hdStep d
  · obtain ⟨hXZero, hdStep⟩ := hReduction33 u hu hLow4 hnn hPair2 hU0Lt hres
    have h := (local_to_strict_pairing_gap_case.sub_of_dominated_dim_eq u S _ hS0.1 hXZero hcont hdStep).2 hfl d
    rw [map_pow, local_to_strict_pairing_gap_case.valuationOrder_pow3] at h
    push_cast at h
    omega

end ArithmeticCore.DiophantineExamples
