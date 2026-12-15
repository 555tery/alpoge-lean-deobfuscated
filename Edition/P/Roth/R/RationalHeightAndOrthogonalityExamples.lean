/- Reading edition
Constructs rational triples of arbitrarily large height illustrating small orthogonal
relations, absence of bounded orthogonal relations, and zero sums without vanishing proper
subsums.
-/

module
public import P.Roth.S.SubspaceAndRadicalBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem rat_infinite_place_intCast (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem rat_sum_infinite_place_mult : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem rat_infinite_place_mult (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [rat_sum_infinite_place_mult] at hle
  omega

theorem card_rat_infinite_places : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := rat_sum_infinite_place_mult
  simp only [rat_infinite_place_mult, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem rat_infinite_place_nonempty : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [card_rat_infinite_places]; exact Nat.one_pos)

theorem rat_finite_place_intCast_le_one (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem rat_finite_place_one (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem rat_finite_norm_of_coord_one {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : finiteNorm2 v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => rat_finite_place_intCast_le_one v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, rat_finite_place_one] at h
    exact h

theorem rat_infinite_norm_intCast {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    infiniteNorm2 w (fun i => (z i : ℚ)) = intSupNorm z := by
  unfold infiniteNorm2 intSupNorm
  simp only [rat_infinite_place_intCast]

theorem rat_relative_height_of_coord_one {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    relativeMultiplicativeHeight (fun i => (z i : ℚ)) = intSupNorm z := by
  have hw : ∀ w : InfinitePlace ℚ, infiniteNorm2 w (fun i => (z i : ℚ)) ^ w.mult = intSupNorm z := fun w => by
    rw [rat_infinite_place_mult, pow_one, rat_infinite_norm_intCast]
  unfold relativeMultiplicativeHeight
  rw [finprod_congr fun v => rat_finite_norm_of_coord_one v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    card_rat_infinite_places, pow_one]

theorem rat_affine_height_of_coord_one {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    absoluteLogProjectiveHeight (fun i => (z i : ℚ)) = Real.log (intSupNorm z) := by
  unfold absoluteLogProjectiveHeight
  rw [rat_relative_height_of_coord_one z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem sup_norm_eq_of_attained_bound {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : intSupNorm z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem log_abs_discr_rat : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem exists_nat_log_gt (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def ratCoordinateForms : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem rat_coordinate_form_dot (r : Fin 3) (x : Fin 3 → ℚ) : ratCoordinateForms r ⬝ᵥ x = x r := by
  simp [ratCoordinateForms, dotProduct, Pi.single_apply]

theorem rat_coordinate_forms_independent : LinearIndependent ℚ ratCoordinateForms := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [ratCoordinateForms]

theorem rat_coordinate_forms_frames :
    PlacewiseLinearIndependent ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => rat_coordinate_forms_independent, fun v hWitness => by simp at hWitness⟩

theorem rat_coordinate_form_height_zero (r : Fin 3) : formHeight2 (ratCoordinateForms r) = 0 := by
  have e : (Fin.cons 1 (ratCoordinateForms r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [ratCoordinateForms, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold formHeight2
  rw [e, rat_affine_height_of_coord_one _ 0 (by simp), sup_norm_eq_of_attained_bound _ 1 0 (by simp) hb, Real.log_one]

theorem rat_coordinate_list_height_zero : listHeight2 ratCoordinateForms = 0 := by
  unfold listHeight2
  simp [rat_coordinate_form_height_zero]

theorem rat_coordinate_log_height_one : subspaceHeightParameter ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold subspaceHeightParameter placesNormProduct
  rw [rat_coordinate_list_height_zero, log_abs_discr_rat, Finset.prod_empty, Real.log_one]
  norm_num

theorem rat_coordinate_form_bound_one : formsComplexity ratCoordinateForms = 1 := by
  unfold formsComplexity
  rw [rat_coordinate_list_height_zero, log_abs_discr_rat]
  norm_num

theorem coordinate_lhs_zero_of_last_zero (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := rat_infinite_place_nonempty
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, rat_coordinate_form_dot, hx, rat_infinite_place_mult, pow_one]
  rw [h0, zero_div]

def coordinatePlaneVector (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def lastUnitVector : Fin 3 → ℤ := ![0, 0, 1]

def zeroSumTriple (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem sup_norm_coordinate_plane_vector (N : ℕ) (hN : 1 ≤ N) : intSupNorm (coordinatePlaneVector N) = N := by
  refine sup_norm_eq_of_attained_bound _ _ 1 (by simp [coordinatePlaneVector]) fun i => ?_
  fin_cases i <;> simp [coordinatePlaneVector, hN]

theorem sup_norm_last_unit_vector : intSupNorm lastUnitVector = 1 := by
  refine sup_norm_eq_of_attained_bound _ _ 2 (by simp [lastUnitVector]) fun i => ?_
  fin_cases i <;> simp [lastUnitVector]

theorem sup_norm_zero_sum_triple (N : ℕ) : intSupNorm (zeroSumTriple N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((zeroSumTriple N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine sup_norm_eq_of_attained_bound _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [zeroSumTriple]
  · simp [zeroSumTriple]
  · exact hj.le

theorem large_height_with_zero_height_normal (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        relativeMultiplicativeHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < absoluteLogProjectiveHeight x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absoluteLogProjectiveHeight y = 0 := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt B
  refine ⟨fun i => (coordinatePlaneVector N i : ℚ), ?_, ?_, ?_, fun i => (lastUnitVector i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [coordinatePlaneVector] at this
  · rw [coordinate_lhs_zero_of_last_zero _ (by simp [coordinatePlaneVector]),
      rat_relative_height_of_coord_one (coordinatePlaneVector N) 0 (by simp [coordinatePlaneVector]),
          sup_norm_coordinate_plane_vector N hN]
    positivity
  · rwa [rat_affine_height_of_coord_one (coordinatePlaneVector N) 0 (by simp [coordinatePlaneVector]),
      sup_norm_coordinate_plane_vector N hN]
  · intro h
    have := congrFun h 2
    simp [lastUnitVector] at this
  · simp [dotProduct, Fin.sum_univ_three, coordinatePlaneVector, lastUnitVector]
  · rw [rat_affine_height_of_coord_one lastUnitVector 2 (by simp [lastUnitVector]), sup_norm_last_unit_vector, Real.log_one]

theorem rat_frame_large_solution_example (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      PlacewiseLinearIndependent ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          relativeMultiplicativeHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * subspaceHeightParameter ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) < absoluteLogProjectiveHeight x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          absoluteLogProjectiveHeight y ≤ A * subspaceHeightParameter ratCoordinateForms (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    large_height_with_zero_height_normal t ((A : ℝ) * subspaceHeightParameter ratCoordinateForms (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, rat_coordinate_forms_frames, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, rat_coordinate_log_height_one]
  positivity

theorem integer_small_product_example (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => ratCoordinateForms (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (ratCoordinateForms (id i) j) * (x j : ℂ)‖ ≤
          intSupNorm x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * formsComplexity ratCoordinateForms < Real.log (intSupNorm x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (intSupNorm y) ≤ A * formsComplexity ratCoordinateForms := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt ((A : ℝ) * formsComplexity ratCoordinateForms)
  refine ⟨Module.finrank_self ℚ, rat_coordinate_forms_independent, coordinatePlaneVector N, ?_, ?_, ?_,
    lastUnitVector, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [coordinatePlaneVector] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [ratCoordinateForms, Pi.single_apply, coordinatePlaneVector]),
      sup_norm_coordinate_plane_vector N hN]
    positivity
  · rwa [sup_norm_coordinate_plane_vector N hN]
  · intro h
    have := congrFun h 2
    simp [lastUnitVector] at this
  · simp [dotProduct, Fin.sum_univ_three, coordinatePlaneVector, lastUnitVector]
  · rw [sup_norm_last_unit_vector, Real.log_one, rat_coordinate_form_bound_one]
    positivity

theorem zero_sum_triple_sum (N : ℕ) : ∑ i : Fin 3, (zeroSumTriple N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, zeroSumTriple]
  ring

theorem zero_sum_triple_no_vanishing_subsum (N : ℕ) (hN : 1 ≤ N) :
    NoVanishingSubsum (n := 2) (fun i : Fin 3 => (zeroSumTriple N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I hNonzero huniv
  have e : ∑ i ∈ I, (zeroSumTriple N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (zeroSumTriple N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := hNonzero; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [zeroSumTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem exists_large_nondegenerate_zero_sum (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ NoVanishingSubsum (n := 2) x ∧ B < absoluteLogProjectiveHeight x := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt B
  refine ⟨fun i => (zeroSumTriple N i : ℚ), zero_sum_triple_sum N,
    zero_sum_triple_no_vanishing_subsum N hN, ?_⟩
  rw [rat_affine_height_of_coord_one (zeroSumTriple N) 0 (by simp [zeroSumTriple]), sup_norm_zero_sum_triple N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem exists_primitive_integer_rescaling {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem relativeLogHeight_eq_mulHeight4 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : relativeMultiplicativeHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem height_primitive_integer_rescaling {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    absoluteLogProjectiveHeight (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have hZero : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold absoluteLogProjectiveHeight
  rw [relativeLogHeight_eq_mulHeight4 _ (smul_ne_zero hc hZero), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def quadraticPowerTriple (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem small_quadratic_relation_trivial (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hNBound : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left hNBound
  have hNonneg6 : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst hNonneg6
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right hNBound

theorem quadratic_triple_normal_height_ge (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (quadraticPowerTriple N i : ℚ)) = 0) : Real.log N ≤ absoluteLogProjectiveHeight y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := exists_primitive_integer_rescaling y hy
  subst hyz
  rw [height_primitive_integer_rescaling c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, quadraticPowerTriple,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := small_quadratic_relation_trivial N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem sup_norm_quadratic_power_triple (N : ℕ) (hN : 1 ≤ N) : intSupNorm (quadraticPowerTriple N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hNCubeLe : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((quadraticPowerTriple N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine sup_norm_eq_of_attained_bound _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact hNCubeLe
  · exact hj.le

theorem rat_coordinate_height_factor_one : hhNonneg2 ratCoordinateForms = 1 := by
  unfold hhNonneg2
  rw [rat_coordinate_list_height_zero, log_abs_discr_rat]
  norm_num

theorem large_vector_avoiding_small_normals (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → absoluteLogProjectiveHeight y ≤ A * hhNonneg2 ratCoordinateForms → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * hhNonneg2 ratCoordinateForms < absoluteLogProjectiveHeight x := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt ((A : ℝ) * hhNonneg2 ratCoordinateForms)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (quadraticPowerTriple N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [quadraticPowerTriple] at this
  · intro y hy hyA hyx
    have := quadratic_triple_normal_height_ge N hN y hy hyx
    linarith
  · rw [rat_affine_height_of_coord_one (quadraticPowerTriple N) 0 (by simp [quadraticPowerTriple]), sup_norm_quadratic_power_triple N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end ArithmeticCore.Roth2.Subspace2
