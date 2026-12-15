/- Reading edition
Combines subalgebra closure properties with valuation order identities to establish
nonnegative boundary orders for both bounds and zero orders for the designated generators.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace boundary_valuation_nonneg

theorem valuation_order_zero3 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]

theorem valuation_order_coe5 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [secondaryOrder]

theorem valuation_order_one5 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_order_coe5]; simp

theorem valuation_order_mul26 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_order_coe5, valuation_order_coe5, valuation_order_coe5, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem valuation_order_inv2 (x : Γ) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_order_zero3]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, valuation_order_coe5, valuation_order_coe5, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem valuation_order_mul_nonneg {x y : Γ} (hx : 0 ≤ secondaryOrder x) (hy : 0 ≤ secondaryOrder y) : 0 ≤ secondaryOrder (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [valuation_order_zero3]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [valuation_order_zero3]
  rw [valuation_order_mul26 _ _ h1 h2]; omega

theorem valuation_order_mul_eq_zero5 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [valuation_order_zero3]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [valuation_order_zero3]
  rw [valuation_order_mul26 _ _ h1 h2]; omega

theorem order_nonneg_div_of_order_zero {x y : Γ} (hx : 0 ≤ secondaryOrder x) (hy : secondaryOrder y = 0) : 0 ≤ secondaryOrder (x / y) := by
  rw [div_eq_mul_inv]; exact valuation_order_mul_nonneg hx (by rw [valuation_order_inv2, hy]; simp)

theorem valuation_order_div_eq_zero5 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact valuation_order_mul_eq_zero5 hx (by rw [valuation_order_inv2, hy]; simp)

theorem order_nonneg_pow {x : Γ} (hx : 0 ≤ secondaryOrder x) (n : ℕ) : 0 ≤ secondaryOrder (x ^ n) := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_nonneg ih hx

theorem valuation_order_pow_eq_zero5 {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_eq_zero5 ih hx

theorem order_nonneg_max {x y : Γ} (hx : 0 ≤ secondaryOrder x) (hy : 0 ≤ secondaryOrder y) : 0 ≤ secondaryOrder (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem valuation_order_max_eq_zero4 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem order_nonneg_finset_sup {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ secondaryOrder (f i)) :
    0 ≤ secondaryOrder (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ secondaryOrder γ) (by show 0 ≤ secondaryOrder 0; rw [valuation_order_zero3])
    (fun _ h1 _ h2 => order_nonneg_max h1 h2) (fun i _ => h i)

theorem valuation_order_sup_eq_zero3 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, secondaryOrder (f i) = 0) :
    secondaryOrder (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => secondaryOrder γ = 0) (by show secondaryOrder 0 = 0; rw [valuation_order_zero3])
    (fun _ h1 _ h2 => valuation_order_max_eq_zero4 h1 h2) (fun i _ => h i)

theorem order_nonneg_of_eq_zero {x : Γ} (h : secondaryOrder x = 0) : 0 ≤ secondaryOrder x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem U_mul {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem unit_mem_inv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem U_div {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact U_mul hx (unit_mem_inv hy)

theorem U_pow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem U_neg {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem U_algebraMap (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem U_two : U R (2 : F) := by
  have := U_algebraMap (R := R) (2 : K); rwa [map_ofNat] at this

theorem four_mem : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem div_mem_of_U2 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem mem_of_U {x : F} (hx : U R x) : x ∈ R := hx.1

theorem det_fin_three_mem (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem minor_mem {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : derivativeBracket D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem cubic_minor_mem {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : m768693 D δ b k ∈ R := by
  unfold m768693 deletedRowDerivativeMinor
  refine mul_mem four_mem (det_fin_three_mem _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem weighted_symbol_mem {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (octicDifference b)) : weightedSymbol D δ b ∈ R := by
  unfold weightedSymbol lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, div_mem_of_U2, minor_mem, hD, hδ, mem_of_U, U_mul, U_div, U_pow, U_two]

theorem first_chart_expression_mem {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : firstChartExpression D δ b ∈ R := by
  unfold firstChartExpression
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, m768693 D δ b k ∈ R := cubic_minor_mem D δ hD hδ hm
  have hLabelBound : ∀ i j, derivativeBracket D b i j ∈ R := minor_mem D hD hm
  apply_rules (maxDepth := 400) [hmi, hLabelBound, mul_mem, add_mem, pow_mem, div_mem_of_U2, U_pow]

theorem second_chart_expression_mem {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : secondChartExpression D δ b ∈ R := by
  unfold secondChartExpression octicDifference
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, m768693 D δ b k ∈ R := cubic_minor_mem D δ hD hδ hm
  have hLabelBound : ∀ i j, derivativeBracket D b i j ∈ R := minor_mem D hD hm
  apply_rules (maxDepth := 400) [hmi, hLabelBound, mul_mem, add_mem, sub_mem, pow_mem, div_mem_of_U2, U_pow]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g))

theorem U_four : U R (4 : F) := by
  have := U_algebraMap (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem valuation_order_zero_of_U {g : F} (hg : U R g) : secondaryOrder (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, valuation_order_inv2] at h2
  omega

theorem coordinate_sup_order_zero {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : secondaryOrder (n746359 w b) = 0 :=
  valuation_order_sup_eq_zero3 _ _ fun i => valuation_order_zero_of_U w hw (hb i)

theorem first_pair_ratio_order_zero {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : secondaryOrder (e721402 w b) = 0 :=
  valuation_order_div_eq_zero5 (valuation_order_max_eq_zero4 (valuation_order_zero_of_U w hw (hb 0)) (valuation_order_zero_of_U w hw (hb 1))) (coordinate_sup_order_zero w hw hb)

theorem octic_ratio_order_zero {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (octicDifference b)) : secondaryOrder (o097893 w b) = 0 :=
  valuation_order_div_eq_zero5 (valuation_order_zero_of_U w hw hbe) (valuation_order_pow_eq_zero5 (coordinate_sup_order_zero w hw hb) 8)

include hD

theorem wronskian_sup_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (f670928 D w b) :=
  order_nonneg_div_of_order_zero (order_nonneg_finset_sup _ _ fun _ => hw _ (minor_mem D hD (fun i => (hb i).1) _ _)) (valuation_order_pow_eq_zero5 (coordinate_sup_order_zero w hw hb) 2)

theorem paired_wronskian_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (o153732 D w b) :=
  order_nonneg_div_of_order_zero (order_nonneg_max (hw _ (minor_mem D hD (fun i => (hb i).1) _ _))
    (hw _ (minor_mem D hD (fun i => (hb i).1) _ _))) (valuation_order_pow_eq_zero5 (coordinate_sup_order_zero w hw hb) 2)

theorem dominance_transfer_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (normalizedFirstMinor D w b) :=
  order_nonneg_div_of_order_zero (hw _ (minor_mem D hD (fun i => (hb i).1) _ _)) (valuation_order_pow_eq_zero5 (coordinate_sup_order_zero w hw hb) 2)

include hδ

theorem combined_generator_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ secondaryOrder (normalizedCubicMinor D w δ b k) :=
  order_nonneg_div_of_order_zero (hw _ (cubic_minor_mem D δ hD hδ (fun i => (hb i).1) k)) (valuation_order_pow_eq_zero5 (coordinate_sup_order_zero w hw hb) 3)

theorem generator_sup_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (normalizedCubicMinorSup D w δ b) :=
  order_nonneg_finset_sup _ _ fun k => combined_generator_order_nonneg D δ w hD hδ hw hb k

theorem primary_bound_sq_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (octicDifference b)) :
    0 ≤ secondaryOrder (primaryBoundSquared D w δ b) := by
  unfold primaryBoundSquared p531163
  have hn := paired_wronskian_order_nonneg D w hD hw hb
  have he := wronskian_sup_order_nonneg D w hD hw hb
  have hm := first_pair_ratio_order_zero w hw hb
  have hnb := octic_ratio_order_zero w hw hb hbe
  refine order_nonneg_max (order_nonneg_max (order_nonneg_pow (valuation_order_mul_nonneg hn he) 2) (order_nonneg_div_of_order_zero (valuation_order_mul_nonneg (order_nonneg_pow he 4) (order_nonneg_pow (order_nonneg_of_eq_zero hnb) 2))
    (valuation_order_mul_eq_zero5 (valuation_order_pow_eq_zero5 hm 4) (valuation_order_max_eq_zero4 hnb (valuation_order_mul_eq_zero5 (valuation_order_zero_of_U w hw U_four) (valuation_order_pow_eq_zero5 hm 8)))))) ?_
  split_ifs
  · exact order_nonneg_pow (hw _ (weighted_symbol_mem D δ hD hδ hb hbe)) 2
  · rw [valuation_order_zero3]

theorem chart_bound_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (chartBound5 D w δ b) := by
  unfold chartBound5
  refine valuation_order_mul_nonneg (order_nonneg_of_eq_zero (coordinate_sup_order_zero w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (first_chart_expression_mem D δ hD hδ hb)
  · exact hw _ (second_chart_expression_mem D δ hD hδ hb)
  · exact hw _ (second_chart_expression_mem D δ hD hδ hb')

omit hD hδ hw in
theorem U_klein_four_permute {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (kleinFourPermute k b i) := by
  fin_cases k <;> fin_cases i <;> simp [kleinFourPermute, swapPairs3] <;> exact hb _

theorem chart_bound_sup_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (chartBoundSup D w δ b) :=
  order_nonneg_finset_sup _ _ fun k => chart_bound_order_nonneg D δ w hD hδ hw (U_klein_four_permute hb k)

theorem secondary_bound_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ secondaryOrder (secondaryBound D w δ b) := by
  unfold secondaryBound
  split_ifs
  · exact valuation_order_mul_nonneg (paired_wronskian_order_nonneg D w hD hw hb) (wronskian_sup_order_nonneg D w hD hw hb)
  · exact chart_bound_sup_order_nonneg D δ w hD hδ hw hb

end val

section toChartAtlas
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem U_select_coordinate_block {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (selectedColumn a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3] <;>
    first | exact ha _ | exact U_mul hζ (ha _)

theorem U_selected_octic_difference (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ base_proof D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (octicDifference (selectedColumn a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, octicDifference, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end toChartAtlas

end boundary_valuation_nonneg

theorem boundary_valuation_nonneg : BoundaryValuationNonneg := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB hVanish
  obtain ⟨R, hRRestrict, hR⟩ := hVanish
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ secondaryOrder (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ base_proof D a, boundary_valuation_nonneg.U R g := fun g hg => hRRestrict g (hB hg)
  have ha : ∀ i, boundary_valuation_nonneg.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : boundary_valuation_nonneg.U R (algebraMap K F z) := boundary_valuation_nonneg.U_algebraMap z
  have hz8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := boundary_valuation_nonneg.U_select_coordinate_block ha hζ
  have hcb := boundary_valuation_nonneg.U_selected_octic_difference D hA hz8
  refine ⟨?_, ?_, fun g hg => boundary_valuation_nonneg.valuation_order_zero_of_U (S.w d) hw (hA g hg)⟩
  · unfold selectedPrimaryBoundSquared
    split_ifs with h1 h2
    · exact boundary_valuation_nonneg.primary_bound_sq_order_nonneg D _ _ hD hδ hw (hc _) (hcb _)
    · exact boundary_valuation_nonneg.order_nonneg_pow (boundary_valuation_nonneg.order_nonneg_max
        (boundary_valuation_nonneg.valuation_order_mul_nonneg (boundary_valuation_nonneg.dominance_transfer_order_nonneg D _ hD hw (hc _))
          (boundary_valuation_nonneg.wronskian_sup_order_nonneg D _ hD hw ha))
        (boundary_valuation_nonneg.order_nonneg_pow (boundary_valuation_nonneg.combined_generator_order_nonneg D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact boundary_valuation_nonneg.order_nonneg_pow (boundary_valuation_nonneg.order_nonneg_max (boundary_valuation_nonneg.wronskian_sup_order_nonneg D _ hD hw ha)
        (boundary_valuation_nonneg.generator_sup_order_nonneg D _ _ hD hδ hw ha)) 4
  · unfold selectedSecondaryBound
    split_ifs with h1 h2
    · exact boundary_valuation_nonneg.secondary_bound_order_nonneg D _ _ hD hδ hw (hc _)
    · exact boundary_valuation_nonneg.chart_bound_sup_order_nonneg D _ _ hD hδ hw (hc _)
    · exact boundary_valuation_nonneg.chart_bound_sup_order_nonneg D _ _ hD hδ hw ha

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
