/- Reading edition
Uses positivity of the minimum kernel to bound filtration dimension differences, proves a
relative dimension sum bound for Frobenius lifts and constructs a scaled left inverse of
the shift matrix.
-/

import P.NumberFields.J.JetExtensionArithmeticFramework

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory MetricCone

namespace StepDimDifferenceLowerBound

private theorem integral_indicator_mul_eq_min {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrable_indicator_mul_indicator (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem min_kernel_quadratic_nonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrable_indicator_mul_indicator (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrable_indicator_mul_indicator (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_indicator_mul_eq_min (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem min_kernel_quadratic_expansion (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have hMinEq : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    hMinEq, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem centered_min_sum_le_mul (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (hNonneg6 : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have hQuadNonneg : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := min_kernel_quadratic_nonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, hNonneg6])
    rw [min_kernel_quadratic_expansion a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero hQuadNonneg
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem sum_min_eq_weighted_of_monotone {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem max_sub_zero_eq_sub_min (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : LocalExpansionData}

private theorem step_dim_mem_unit_interval (y : A.M.F) (s : ℝ) : 0 ≤ FiniteRankModel.size2 (y.step s) ∧
    FiniteRankModel.size2 (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (FiniteRankModel.dim_strictMono.monotone le_top).trans_eq ?_⟩
  rw [FiniteRankModel.dim_top, A.mass2]
  simp

private theorem step_dim_sub_monotone (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    FiniteRankModel.size2 (y.step ((R : ℝ) - j)) :=
  fun _ _ h => FiniteRankModel.dim_strictMono.monotone (y.anti (by gcongr))

private theorem centered_norm_sq_eq_min_sum {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) :
    norm2 y.center2 ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (FiniteRankModel.size2 (y.step ((R : ℝ) - j))) (FiniteRankModel.size2 (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), FiniteRankModel.size2 (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.state_comparison_of_same_subset
  have norm := hy.norm_sq_eq_weighted_step_sum
  rw [A.mass2] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * FiniteRankModel.size2 (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * FiniteRankModel.size2 (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), FiniteRankModel.size2 (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [Filtration2.normOf_truncation_sq (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass2),
      sum_min_eq_weighted_of_monotone (step_dim_sub_monotone y R),
    coeff, ← mean, norm]
  ring

end StepDimDifferenceLowerBound

open StepDimDifferenceLowerBound in
theorem step_dim_positive_part_sum_lower_bound : StepDimDifferenceLowerBound := by
  intro A y z R' R hy hz
  have my := hy.state_comparison_of_same_subset
  have hZAux := hz.state_comparison_of_same_subset
  rw [A.mass2, mul_one] at my hZAux
  have cast_val_of_dvd := centered_min_sum_le_mul (fun j => FiniteRankModel.size2 (y.step ((R' : ℝ) - j)))
      (fun i => FiniteRankModel.size2 (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (step_dim_mem_unit_interval y _).1) (fun j => (step_dim_mem_unit_interval y _).2)
        (fun i => (step_dim_mem_unit_interval z _).1)
    (fun i => (step_dim_mem_unit_interval z _).2) (normOf_nonneg y.center2) (normOf_nonneg z.center2) (centered_norm_sq_eq_min_sum hy)
        (centered_norm_sq_eq_min_sum hz)
  simp only [max_sub_zero_eq_sub_min, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← hZAux] at cast_val_of_dvd
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [cast_val_of_dvd]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory NumberField

private abbrev singletonMatrix {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem scalar_matrix_mul {R : Type} [CommRing R] (a b : R) : singletonMatrix (a * b) =
    singletonMatrix a * singletonMatrix b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem singleton_matrix_add {R : Type} [CommRing R] (a b : R) : singletonMatrix (a + b) =
    singletonMatrix a + singletonMatrix b := by
  ext i j
  simp

private theorem op_mono (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.CoordPolynomial)
    {S S' : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem scalar_op_frobenius_lift_le2 (A : LocalExpansionData) (ℓ : Nat.Primes) (c : A.CoordPolynomial) (U : A.M.Sub Unit) :
    A.B.op ℓ (singletonMatrix c) (A.B.placeImage ℓ U) ≤ A.B.placeImage ℓ U := by
  refine (A.B.op_sub ℓ _ U).trans ((A.B.placeImage ℓ).mono ?_)
  have e : toFieldMatrix (singletonMatrix c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ U).trans (SubmoduleModel.Sub.map_one2 U).le

private theorem frobenius_lift_top_eq_origin (A : LocalExpansionData) (ℓ : Nat.Primes) : A.B.placeImage ℓ (⊤ : A.M.Sub Unit) =
    (A.bracket2 ℓ).T.o := by
  rw [A.B.embeddingEq]
  exact (A.bracket2 ℓ).lift_top2

private theorem frobenius_lift_le_origin2 (A : LocalExpansionData) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.placeImage ℓ U ≤
    (A.bracket2 ℓ).T.o := by
  rw [← frobenius_lift_top_eq_origin A ℓ]
  exact (A.B.placeImage ℓ).mono le_top

private theorem scalar_op_origin_le (A : LocalExpansionData) (ℓ : Nat.Primes) (c : A.CoordPolynomial) :
    A.B.op ℓ (singletonMatrix c) (A.bracket2 ℓ).T.o ≤ (A.bracket2 ℓ).T.o := by
  rw [← frobenius_lift_top_eq_origin A ℓ]
  exact scalar_op_frobenius_lift_le2 A ℓ c ⊤

private theorem nat_scalar_op_lift_eq_of_not_dvd (A : LocalExpansionData) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (singletonMatrix (m : A.CoordPolynomial)) (A.B.placeImage ℓ U) = A.B.placeImage ℓ U := by
  have e : singletonMatrix (m : A.CoordPolynomial) = intMatrixCast A.CoordPolynomial ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.placeImage ℓ U ∈ (A.bracket2 ℓ).T.C Unit := (A.B.pure2 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hWitness : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.op_intMatrix, A.B.shiftOverlap ℓ _ hC _ hm0, hWitness, Nat.cast_zero]
  exact Closed2.shift_zero hC

private theorem scalar_op_le_op_origin (A : LocalExpansionData) (ℓ : Nat.Primes) (c : A.CoordPolynomial) {S : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit}
    (h : S ≤ (A.bracket2 ℓ).T.o) : A.B.op ℓ (singletonMatrix c) S ≤ A.B.op ℓ (singletonMatrix c) (A.bracket2 ℓ).T.o :=
  op_mono A ℓ _ h

private theorem lift_le_sup_inf_of_coprime (A : LocalExpansionData) (ℓ : Nat.Primes) (α β : A.CoordPolynomial) (hαβ : IsCoprimeAt ℓ α β)
    (Y Z : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit) (hY : A.B.op ℓ (singletonMatrix α) (A.bracket2 ℓ).T.o ≤ Y)
    (hDataZ : A.B.op ℓ (singletonMatrix β) (A.bracket2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.placeImage ℓ U ≤ (A.B.placeImage ℓ U ⊓ Y) ⊔ (A.B.placeImage ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.CoordPolynomial) (W : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit), A.B.op ℓ (singletonMatrix c) (A.bracket2 ℓ).T.o ≤ W →
      A.B.op ℓ (singletonMatrix (d * c)) (A.B.placeImage ℓ U) ≤ A.B.placeImage ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (scalar_op_frobenius_lift_le2 A ℓ _ U) ?_
    rw [mul_comm, scalar_matrix_mul, A.B.op_mul]
    exact (scalar_op_le_op_origin A ℓ c ((scalar_op_frobenius_lift_le2 A ℓ d U).trans (frobenius_lift_le_origin2 A ℓ U))).trans hW
  calc A.B.placeImage ℓ U = A.B.op ℓ (singletonMatrix (m : A.CoordPolynomial)) (A.B.placeImage ℓ U) := (nat_scalar_op_lift_eq_of_not_dvd A ℓ m hm U).symm
    _ = A.B.op ℓ (singletonMatrix (x * α) + singletonMatrix (y * β)) (A.B.placeImage ℓ U) := by rw [← singleton_matrix_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hDataZ))

private theorem rel_add_eq_rel_inf_of_coprime (A : LocalExpansionData) (ℓ : Nat.Primes) (α β : A.CoordPolynomial) (hαβ : IsCoprimeAt ℓ α β)
    (Y Z : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit) (hY : A.B.op ℓ (singletonMatrix α) (A.bracket2 ℓ).T.o ≤ Y)
    (hDataZ : A.B.op ℓ (singletonMatrix β) (A.bracket2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) Y + (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) Z =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (Y ⊓ Z) := by
  have val_sup_add_val_inf2 := (A.bracket2 ℓ).T.rel_add_rel_eq_rel_sup_add_rel_inf (A := A.B.placeImage ℓ U) (B := A.B.placeImage ℓ U)
      (a := A.B.placeImage ℓ U ⊓ Y)
    (b := A.B.placeImage ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.bracket2 ℓ).T.rel_refl, (A.bracket2 ℓ).T.rel_refl, sup_idem, inf_idem,
    (A.bracket2 ℓ).T.rel_eq_zero_of_le (lift_le_sup_inf_of_coprime A ℓ α β hαβ Y Z hY hDataZ U), zero_add] at val_sup_add_val_inf2
  rw [val_sup_add_val_inf2, ← (A.bracket2 ℓ).T.rel_refl (A.B.placeImage ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem coprime_away_mul_right {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : IsCoprimeAt ℓ a b)
    (hc : IsCoprimeAt ℓ a c) : IsCoprimeAt ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem coprime_away_one_right {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : IsCoprimeAt ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem sum_rel_lift_le_of_pairwise_coprime : CoprimeRelSumBound := by
  intro A ℓ k a Y X U hUCondition hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (Y v) =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (s.inf Y) ∧ A.B.op ℓ (singletonMatrix (∏ v ∈ s, a v)) (A.bracket2 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.bracket2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hWitness ih =>
      have hcop : IsCoprimeAt ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => coprime_away_mul_right ℓ) (coprime_away_one_right ℓ _)
          fun w hw => hUCondition (fun e => hWitness (e ▸ hw))
      rw [Finset.sum_insert hWitness, Finset.inf_insert, Finset.prod_insert hWitness, ih.1]
      refine ⟨rel_add_eq_rel_inf_of_coprime A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [scalar_matrix_mul, A.B.op_mul]
        exact (op_mono A ℓ _ (scalar_op_origin_le A ℓ _)).trans (hY v).1
      · rw [mul_comm, scalar_matrix_mul, A.B.op_mul]
        exact (op_mono A ℓ _ (scalar_op_origin_le A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.bracket2 ℓ).T.rel_anti_right _ (Finset.le_inf fun v _ => (hY v).2)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory

namespace ScaledShiftLeftInverse

def shiftMatrixScaledLeftInverse {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem mul_shiftMatrix_apply {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * LocalModels.shiftMatrix α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, LocalModels.shiftMatrix, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ScaledShiftLeftInverse

open ScaledShiftLeftInverse in
theorem exists_shift_matrix_scaled_left_inv : ScaledShiftLeftInverse := by
  intro R _ s Q e
  refine ⟨shiftMatrixScaledLeftInverse s Q e, ?_, ?_⟩
  · ext i k
    rw [mul_shiftMatrix_apply]
    simp only [shiftMatrixScaledLeftInverse, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have hNonzero : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right hNonzero, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have hNonzero : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hNonzero]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [shiftMatrixScaledLeftInverse, ite_eq_left h]⟩
    · exact Or.inl (by simp only [shiftMatrixScaledLeftInverse, ite_eq_right h])

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end
