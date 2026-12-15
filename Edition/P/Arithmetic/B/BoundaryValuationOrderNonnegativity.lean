/- Reading edition
Combines closure properties of stable subalgebras with valuation order inequalities to
establish nonnegative boundary orders for expressions built from four coordinates and
their derivatives.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace boundary_valuation_nonneg

theorem valuationOrder_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [secondaryOrder]

theorem valuationOrder_zero : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]

theorem valuationOrder_one4 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuationOrder_coe]; simp

theorem valuationOrder_mul4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, valuationOrder_coe, valuationOrder_coe, valuationOrder_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem valuationOrder_inv (a : Γ) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [valuationOrder_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, valuationOrder_coe, valuationOrder_coe]
  simp

theorem valuationOrder_mul_nonneg {a b : Γ} (ha : 0 ≤ secondaryOrder a) (hb : 0 ≤ secondaryOrder b) : 0 ≤ secondaryOrder (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [valuationOrder_zero]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [valuationOrder_zero]
  rw [valuationOrder_mul4 h1 h2]; omega

theorem order_mul_nonpos {a b : Γ} (ha : secondaryOrder a ≤ 0) (hb : secondaryOrder b ≤ 0) : secondaryOrder (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [valuationOrder_zero]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [valuationOrder_zero]
  rw [valuationOrder_mul4 h1 h2]; omega

theorem valuationOrder_pow_nonneg {a : Γ} (ha : 0 ≤ secondaryOrder a) (n : ℕ) : 0 ≤ secondaryOrder (a ^ n) := by
  induction n with
  | zero => simp [valuationOrder_one4]
  | succ n ih => rw [pow_succ]; exact valuationOrder_mul_nonneg ih ha

theorem order_pow_nonpos {a : Γ} (ha : secondaryOrder a ≤ 0) (n : ℕ) : secondaryOrder (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [valuationOrder_one4]
  | succ n ih => rw [pow_succ]; exact order_mul_nonpos ih ha

theorem order_div_nonneg {a b : Γ} (ha : 0 ≤ secondaryOrder a) (hb : secondaryOrder b ≤ 0) : 0 ≤ secondaryOrder (a / b) := by
  rw [div_eq_mul_inv]; exact valuationOrder_mul_nonneg ha (by rw [valuationOrder_inv]; omega)

theorem order_div_nonpos {a b : Γ} (ha : secondaryOrder a ≤ 0) (hb : 0 ≤ secondaryOrder b) : secondaryOrder (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact order_mul_nonpos ha (by rw [valuationOrder_inv]; omega)

theorem valuationOrder_max_nonneg {a b : Γ} (ha : 0 ≤ secondaryOrder a) (hb : 0 ≤ secondaryOrder b) : 0 ≤ secondaryOrder (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_max_nonpos {a b : Γ} (ha : secondaryOrder a ≤ 0) (hb : secondaryOrder b ≤ 0) : secondaryOrder (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_nonneg {a b : Γ} (ha : 0 ≤ secondaryOrder a) (hb : 0 ≤ secondaryOrder b) : 0 ≤ secondaryOrder (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_nonpos {a b : Γ} (ha : secondaryOrder a ≤ 0) (hb : secondaryOrder b ≤ 0) : secondaryOrder (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem bot_eq_zero2 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem order_finset_sup_nonneg {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ secondaryOrder (f i)) :
    0 ≤ secondaryOrder (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ secondaryOrder a) (by rw [bot_eq_zero2]; simp [valuationOrder_zero])
    (fun _ ha _ hb => valuationOrder_max_nonneg ha hb) (fun i _ => h i)

theorem order_finset_sup_nonpos {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, secondaryOrder (f i) ≤ 0) :
    secondaryOrder (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => secondaryOrder a ≤ 0) (by rw [bot_eq_zero2]; simp [valuationOrder_zero])
    (fun _ ha _ hb => order_max_nonpos ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem unitIn_mul {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem unitIn_inv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem unitIn_div {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact unitIn_mul hx (unitIn_inv hy)

theorem unitIn_neg {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem unitIn_pow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem unitIn_two : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def PairwiseUnits (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem vertex_input_comp_perm {v : Fin 4 → F} (h : PairwiseUnits R v) (σ : Equiv.Perm (Fin 4)) : PairwiseUnits R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem vertex_input_fine_coordinates {v : Fin 4 → F} (h : PairwiseUnits R v) (i : Fin 3) : PairwiseUnits R (permutePairing i v) :=
  vertex_input_comp_perm h _

theorem vertex_input_swap_pairs {v : Fin 4 → F} (h : PairwiseUnits R v) : PairwiseUnits R (swapPairs3 v) := by
  have key : ∀ i, ∃ j, swapPairs3 v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem blockVector_mem (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : ArithmeticCore.DiophantineExamples.logDeriv2 D g ∈ R := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem rankIndex_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : ArithmeticCore.DiophantineExamples.halfSymbol D δ g h ∈ R := by
  unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (unitIn_mul hg hh).2) unitIn_two.2

theorem tripleForm_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : ArithmeticCore.DiophantineExamples.quadraticSymbol D δ q g h ∈ R := by
  unfold ArithmeticCore.DiophantineExamples.quadraticSymbol
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (unitIn_pow hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (unitIn_pow hh 2).2
  have a := rankIndex_mem hD hδ hg hh
  have b := blockVector_mem hD hg
  have c := blockVector_mem hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem order_eq_zero_of_U (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) {x : F} (hx : U R x) : secondaryOrder (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, valuationOrder_inv] at h2; omega

end

end boundary_valuation_nonneg

namespace boundary_valuation_nonneg

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem div_mem_of_U {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem coordinate_sup_order_zero2 (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) (hWitness : PairwiseUnits R v) :
    secondaryOrder (n746359 w v) = 0 := by
  unfold ArithmeticCore.ValuationComplexes.n746359
  have h1 := order_finset_sup_nonneg Finset.univ (fun i => w (v i)) fun i => (order_eq_zero_of_U hw (hWitness i i).1).ge
  have h2 := order_finset_sup_nonpos Finset.univ (fun i => w (v i)) fun i => (order_eq_zero_of_U hw (hWitness i i).1).le
  omega

theorem scaled_coordinate_bound_order_zero (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) (hWitness : PairwiseUnits R v) :
    secondaryOrder (pairMaxRatio w v) = 0 := by
  unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
  have a : ∀ i, secondaryOrder (w (v i)) = 0 := fun i => order_eq_zero_of_U hw (hWitness i i).1
  have n := coordinate_sup_order_zero2 hw hWitness
  have h1 := order_div_nonneg (order_min_nonneg (valuationOrder_max_nonneg (a 0).ge (a 1).ge)
      (valuationOrder_max_nonneg (a 2).ge (a 3).ge)) n.le
  have h2 := order_div_nonpos (order_min_nonpos (order_max_nonpos (a 0).le (a 1).le) (order_max_nonpos (a 2).le (a 3).le)) n.ge
  omega

theorem pp_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) (hWitness : PairwiseUnits R v) (i j : Fin 4) :
    0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.pp D w v i j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  exact order_div_nonneg (hw _ (mul_mem (mul_mem (hWitness i i).1.1 (hWitness j j).1.1)
    (pow_mem (blockVector_mem hD (unitIn_div (hWitness i i).1 (hWitness j j).1)) 7))) (order_pow_nonpos
        (coordinate_sup_order_zero2 hw hWitness).le 2)

theorem full_pair_bound_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) (hWitness : PairwiseUnits R v) :
    0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.f670928 D w v) := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  exact order_finset_sup_nonneg _ _ fun c => pp_order_nonneg hD hw hWitness c.1 c.2

theorem valuationOrder_nonneg_of_units (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) (hWitness : PairwiseUnits R v) :
    0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.o153732 D w v) := by
  unfold ArithmeticCore.DiophantineExamples.o153732
  exact valuationOrder_max_nonneg (pp_order_nonneg hD hw hWitness 0 1) (pp_order_nonneg hD hw hWitness 2 3)

theorem block_end_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g))
    (hWitness : PairwiseUnits R v) : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.normalizedRankWeight D w δ v) := by
  unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
  exact order_div_nonneg (hw _ (mul_mem (prod_mem fun i _ => (hWitness i i).1.1)
    (pow_mem (rankIndex_mem hD hδ (unitIn_div (hWitness 1 1).1 (hWitness 3 3).1) (unitIn_div (hWitness 2 2).1 (hWitness 3 3).1)) 7)))
    (order_pow_nonpos (coordinate_sup_order_zero2 hw hWitness).le 4)

theorem scaledPairSumHalfSymbol_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hWitness : PairwiseUnits R v) :
    ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ v ∈ R := by
  unfold ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol
  exact div_mem_of_U (mul_mem (hWitness 0 1).2.1
    (rankIndex_mem hD hδ (unitIn_div (hWitness 1 1).1 (hWitness 3 3).1) (unitIn_div (hWitness 0 1).2 (hWitness 3 3).1)))
    (unitIn_mul (hWitness 1 1).1 (hWitness 3 3).1)

theorem pair_symbol_bound_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g))
    (hWitness : PairwiseUnits R v) : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ v) := by
  unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
  split_ifs
  · exact valuationOrder_mul_nonneg (hw _ (mul_mem (prod_mem fun i _ => (hWitness i i).1.1)
      (pow_mem (scaledPairSumHalfSymbol_mem hD hδ hWitness) 7))) (valuationOrder_pow_nonneg (coordinate_sup_order_zero2 hw hWitness).ge 3)
  · exact block_end_order_nonneg hD hδ hw hWitness
  · exact block_end_order_nonneg hD hδ hw (vertex_input_swap_pairs hWitness)

theorem refined_radius_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g))
    (hWitness : PairwiseUnits R v) : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.localValuationBound D w δ v) := by
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  have e := full_pair_bound_order_nonneg hD hw hWitness
  have n := valuationOrder_nonneg_of_units hD hw hWitness
  have s := scaled_coordinate_bound_order_zero hw hWitness
  have j := pair_symbol_bound_order_nonneg hD hδ hw hWitness
  have a : secondaryOrder (w (v 0 + v 1)) = 0 := order_eq_zero_of_U hw (hWitness 0 1).2
  have m := coordinate_sup_order_zero2 hw hWitness
  exact valuationOrder_max_nonneg (valuationOrder_max_nonneg (valuationOrder_pow_nonneg (valuationOrder_mul_nonneg e n) 7)
    (valuationOrder_pow_nonneg (order_div_nonneg (valuationOrder_mul_nonneg (valuationOrder_pow_nonneg
        (order_div_nonneg a.ge m.le) 7) (valuationOrder_pow_nonneg e 2)) (order_pow_nonpos s.le 5)) 7))
    (valuationOrder_max_nonneg (valuationOrder_mul_nonneg (valuationOrder_pow_nonneg (valuationOrder_mul_nonneg s.ge e) 6)
        (valuationOrder_pow_nonneg j 8)) (valuationOrder_pow_nonneg j 14))

theorem total_radius_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g))
    (hWitness : PairwiseUnits R v) : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ v) := by
  unfold ArithmeticCore.DiophantineExamples.pairingGrowth
  split_ifs
  · exact refined_radius_order_nonneg hD hδ hw (vertex_input_fine_coordinates hWitness _)
  · exact valuationOrder_pow_nonneg (valuationOrder_max_nonneg (full_pair_bound_order_nonneg hD hw hWitness)
      (order_finset_sup_nonneg _ _ fun _ => block_end_order_nonneg hD hδ hw (vertex_input_comp_perm hWitness _))) 14

theorem log_height_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hWitness : PairwiseUnits R v) : ArithmeticCore.DiophantineExamples.auxiliaryExpression D δ q v ∈ R := by
  unfold ArithmeticCore.DiophantineExamples.auxiliaryExpression
  exact tripleForm_mem hD hδ hq (unitIn_div (unitIn_neg (hWitness 1 1).1) (hWitness 3 3).1)
    (unitIn_div (unitIn_neg (hWitness 2 2).1) (hWitness 3 3).1)

theorem auxiliary_form_mem_of_sum_eq_zero (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hWitness : PairwiseUnits R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    ArithmeticCore.DiophantineExamples.hAConditions D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := unitIn_div (hWitness 0 1).2 (hWitness 3 3).1
  have hU : U R (-v 1 / v 3) := unitIn_div (unitIn_neg (hWitness 1 1).1) (hWitness 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact unitIn_pow (unitIn_neg (unitIn_div (hWitness 2 2).1 (hWitness 3 3).1)) 2
  dsimp only [ArithmeticCore.DiophantineExamples.hAConditions]
  exact div_mem_of_U (add_mem (mul_mem (pow_mem hb.1 2) (tripleForm_mem hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (blockVector_mem hD hU)) (sub_mem (blockVector_mem hD hb) (blockVector_mem hD hU)))) h1

theorem torus_conjugate_mem (hD : ∀ g ∈ R, D g ∈ R) (hWitness : PairwiseUnits R v) :
    ArithmeticCore.DiophantineExamples.sumLogDerivRatios D v ∈ R := by
  unfold ArithmeticCore.DiophantineExamples.sumLogDerivRatios
  exact add_mem (blockVector_mem hD (unitIn_div (hWitness 0 0).1 (hWitness 1 1).1)) (blockVector_mem hD
      (unitIn_div (hWitness 2 2).1 (hWitness 3 3).1))

theorem admissible_auxiliary_value_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hWitness : PairwiseUnits R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : ArithmeticCore.DiophantineExamples.IsAdmissibleAuxiliaryValue D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact div_mem_of_U (auxiliary_form_mem_of_sum_eq_zero hD hδ hq hWitness hs h3) (hWitness 0 0).1
  · exact div_mem_of_U (log_height_mem hD hδ hq hWitness) (hWitness 0 0).1
  · exact add_mem (div_mem_of_U (mul_mem (hWitness 0 0).1.1 (log_height_mem hD hδ hq (vertex_input_comp_perm hWitness _)))
      (unitIn_pow (hWitness 2 2).1 2))
      (div_mem_of_U (mul_mem (blockVector_mem hD (unitIn_div (hWitness 1 1).1 (hWitness 3 3).1))
          (torus_conjugate_mem hD hWitness)) (hWitness 2 2).1)

theorem binary_encode_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ secondaryOrder (w g)) {u : Fin 4 → F} (hu : PairwiseUnits R u) (hs : ∑ i, u i = 0)
    (hNonzero : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.to_absolute_value_apply
        D w δ q u k) := by
  unfold ArithmeticCore.DiophantineExamples.to_absolute_value_apply
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have hWitness := vertex_input_comp_perm hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := admissible_auxiliary_value_mem hD hδ hq hWitness hs' (hNonzero _) hc
    unfold ArithmeticCore.DiophantineExamples.nu2
    exact valuationOrder_pow_nonneg (hw _ (div_mem_of_U (mul_mem (pow_mem (prod_mem fun i _ => (hWitness i i).1.1) 2)
      (pow_mem hE 7)) (hWitness 0 0).1)) 7
  · simp [valuationOrder_zero]

end

end boundary_valuation_nonneg

theorem boundary_valuation_nonneg : DirectionalOrderNonnegativity := by
  intro K F _ _ _ _ _ D u hSolution S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → boundary_valuation_nonneg.PairwiseUnits R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, hRRestrict, hR⟩ := hF
    exact boundary_valuation_nonneg.total_radius_order_nonneg (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R hRRestrict)
  · obtain ⟨R, hRRestrict, hR⟩ := hF
    exact boundary_valuation_nonneg.binary_encode_order_nonneg (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R hRRestrict) hSolution.eq hSolution.ne k

end ArithmeticCore.DiophantineExamples
