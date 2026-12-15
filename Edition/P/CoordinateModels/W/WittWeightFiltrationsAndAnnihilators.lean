/- Reading edition
Establishes weighted support bounds for polynomial operations, characterizes vanishing by
Witt derivatives, and derives filtration estimates and dimension inequalities for bounded
annihilators.
-/

module
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem prime_cast_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem multiIndexWeight_single (ω : ι → ℝ) (v : CoordIndex dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem index_weight_zero (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem index_weight_eq_sum_support (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem index_weight_add_weights (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  simp only [index_weight_eq_sum_support, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem slot_degree_zero [DecidableEq ι] (l : ι) : slotDegree p (0 : WittMultiIndex dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem slot_degree_add [DecidableEq ι] (a b : WittMultiIndex dep) (l : ι) : slotDegree p (a + b) l =
    slotDegree p a l + slotDegree p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem slot_degree_single [DecidableEq ι] (v : CoordIndex dep) (k : ℕ) (l : ι) :
    slotDegree p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [slotDegree, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem coord_weight_pos (v : CoordIndex dep) : 0 < coordWeight p v := by
  exact div_pos (pow_pos prime_cast_pos _) (pow_pos prime_cast_pos _)
theorem coord_weight_le_one (v : CoordIndex dep) : coordWeight p v ≤ 1 := by
  rw [coordWeight, div_le_one (pow_pos prime_cast_pos _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem multiIndexWeight_add (ω : ι → ℝ) (a b : WittMultiIndex dep) : indexWeight p ω (a + b) =
    indexWeight p ω a + indexWeight p ω b := map_add _ _ _
theorem indexWeight_nonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : WittMultiIndex dep) : 0 ≤ indexWeight p ω a := by
  rw [index_weight_eq_sum_support]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (coord_weight_pos v).le)
theorem indexWeight_mono {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : WittMultiIndex dep) : indexWeight p ω a ≤ indexWeight p ω' a := by
  rw [index_weight_eq_sum_support, index_weight_eq_sum_support]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (coord_weight_pos v).le) (Nat.cast_nonneg _)
theorem indexWeight_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ l, ω l * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [index_weight_zero, slot_degree_zero]
  | add a b ha hb =>
    rw [multiIndexWeight_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slot_degree_add]; push_cast; ring
  | single v k =>
    rw [multiIndexWeight_single, Finset.sum_eq_single v.1.1]
    · rw [slot_degree_single, ite_eq_left rfl, coordWeight]; push_cast; ring
    · intro l _ hl
      rw [slot_degree_single, ite_eq_right hl.symm]; simp
    · simp
theorem finite_index_weight_le [Finite ι] (γ : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a ≤ γ}.Finite := by
  classical
  let b : WittMultiIndex dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / coordWeight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : indexWeight p 1 a = indexWeight p 1 (a.erase v) + indexWeight p 1 (Finsupp.single v (a v)) := by
    rw [← multiIndexWeight_add, Finsupp.erase_add_single]
  have hEraseWeightNonneg : 0 ≤ indexWeight p 1 (a.erase v) := indexWeight_nonneg (fun _ => zero_le_one) _
  have hTermLe : (a v : ℝ) * coordWeight p v ≤ γ := by
    have ha' : indexWeight p 1 a ≤ γ := ha
    rw [hsplit, multiIndexWeight_single, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / coordWeight p v⌉₊ : ℕ) := ((le_div_iff₀ (coord_weight_pos v)).2 hTermLe).trans (Nat.le_ceil _)
  exact_mod_cast hceil

section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : CoordPolynomial K dep}

theorem mem_weightAtMost_iff : Q ∈ weightAtMost p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a ≤ γ := Iff.rfl
theorem mem_weight_lt_iff : Q ∈ weightBelow p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a < γ := Iff.rfl
theorem mem_weightedDegGeOne : Q ∈ weightAtLeast p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ indexWeight p ω a := Iff.rfl
theorem mem_weight_gt_iff : Q ∈ weightAbove p dep K ω γ ↔ ∀ a ∈ Q.support, γ < indexWeight p ω a := Iff.rfl
theorem mem_exactWeight_iff : Q ∈ exactWeight p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a = γ := Iff.rfl

theorem exists_add_of_mem_mul_support {a : WittMultiIndex dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem mul_mem_weightAtMost (h : Q ∈ weightAtMost p dep K ω γ) (h' : R ∈ weightAtMost p dep K ω γ') :
    Q * R ∈ weightAtMost p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (multiIndexWeight_add ω b c).trans_le (add_le_add (mem_weightAtMost_iff.1 h b hb) (mem_weightAtMost_iff.1 h' c hc))
theorem mul_mem_weight_lt_of_le_lt (h : Q ∈ weightAtMost p dep K ω γ) (h' : R ∈ weightBelow p dep K ω γ') :
    Q * R ∈ weightBelow p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (multiIndexWeight_add ω b c).trans_lt (add_lt_add_of_le_of_lt (mem_weightAtMost_iff.1 h b hb) (mem_weight_lt_iff.1 h' c hc))
theorem mul_mem_weight_ge (h : Q ∈ weightAtLeast p dep K ω γ) (h' : R ∈ weightAtLeast p dep K ω γ') :
    Q * R ∈ weightAtLeast p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (add_le_add (mem_weightedDegGeOne.1 h b hb) (mem_weightedDegGeOne.1 h' c hc)).trans_eq (multiIndexWeight_add ω b c).symm
theorem mul_mem_weight_gt_of_gt_ge (h : Q ∈ weightAbove p dep K ω γ) (h' : R ∈ weightAtLeast p dep K ω γ') :
    Q * R ∈ weightAbove p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (add_lt_add_of_lt_of_le (mem_weight_gt_iff.1 h b hb) (mem_weightedDegGeOne.1 h' c hc)).trans_eq (multiIndexWeight_add ω b c).symm
theorem weightedHomog_mul_mem (h : Q ∈ exactWeight p dep K ω γ) (h' : R ∈ exactWeight p dep K ω γ') :
    Q * R ∈ exactWeight p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (multiIndexWeight_add ω b c).trans (congrArg₂ (· + ·) (mem_exactWeight_iff.1 h b hb) (mem_exactWeight_iff.1 h' c hc))

omit [Fact p.Prime] in
private theorem weight_of_mem_one_support {a : WittMultiIndex dep} (ha : a ∈ (1 : CoordPolynomial K dep).support) :
    indexWeight p ω a = 0 := by
  rw [← C_1] at ha
  rw [WittAuxiliary.WeightedBounds.eq_zero_of_mem_support_C ha, index_weight_zero]

theorem pow_mem_weight_le (h : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightAtMost p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightAtMost_iff.2 fun a ha => (weight_of_mem_one_support ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih h
theorem pow_mem_weight_ge (h : Q ∈ weightAtLeast p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightAtLeast p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightedDegGeOne.2 fun a ha => (weight_of_mem_one_support ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weight_ge ih h
theorem weightedHomog_pow_mem (h : Q ∈ exactWeight p dep K ω γ) (k : ℕ) : Q ^ k ∈ exactWeight p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_exactWeight_iff.2 fun a ha => weight_of_mem_one_support ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact weightedHomog_mul_mem ih h

variable [Fintype ι] [DecidableEq ι]

private theorem weight_of_mem_diff_support {I a : WittMultiIndex dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, indexWeight p ω a = indexWeight p ω b - indexWeight p ω I := by
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [indexWeight_eq_sum, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem weight_le_of_mem_translate_support (hω : ∀ l, 0 ≤ ω l) {y : CoordinateFamily p ι K} {a :
    WittMultiIndex dep} (ha : a ∈ (translateWitt dep K y Q).support) :
    ∃ b ∈ Q.support, indexWeight p ω a ≤ indexWeight p ω b := by
  obtain ⟨b, hb, e, -⟩ := slot_degree_of_mem_translate_support ha
  refine ⟨b, hb, ?_⟩
  rw [indexWeight_eq_sum, indexWeight_eq_sum]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (slotDegree p a l : ℝ) ≤ slotDegree p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := prime_cast_pos
  gcongr

private theorem weight_eq_of_mem_translate_support {y : CoordinateFamily p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : WittMultiIndex dep}
    (ha : a ∈ (translateWitt dep K y Q).support) : ∃ b ∈ Q.support, indexWeight p ω a = indexWeight p ω b := by
  obtain ⟨b, hb, -, e⟩ := slot_degree_of_mem_translate_support ha
  refine ⟨b, hb, ?_⟩
  rw [indexWeight_eq_sum, indexWeight_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem deriv_mem_weightedDegLe (I : WittMultiIndex dep) (h : Q ∈ weightAtMost p dep K ω γ) : D p K I Q ∈
    weightAtMost p dep K ω (γ - indexWeight p ω I) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_mem_diff_support ha ω
  linarith [mem_weightAtMost_iff.1 h b hb]
theorem diff_mem_weight_eq (I : WittMultiIndex dep) (h : Q ∈ exactWeight p dep K ω γ) : D p K I Q ∈
    exactWeight p dep K ω (γ - indexWeight p ω I) := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_mem_diff_support ha ω
  rw [e, mem_exactWeight_iff.1 h b hb]
theorem translate_mem_weight_lt (hω : ∀ l, 0 ≤ ω l) (y : CoordinateFamily p ι K) (h : Q ∈ weightBelow p dep K ω γ) :
    translateWitt dep K y Q ∈ weightBelow p dep K ω γ := by
  refine mem_weight_lt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_le_of_mem_translate_support hω ha
  exact e.trans_lt (mem_weight_lt_iff.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_vanishing_iff_translate {y : CoordinateFamily p ι K} : Q ∈ translatedWeightAbove dep K y ω γ ↔
    translateWitt dep K y Q ∈ weightAbove p dep K ω γ := Iff.rfl

theorem mem_vanishing_iff_ev_diff_eq_zero {y : CoordinateFamily p ι K} :
    Q ∈ translatedWeightAbove dep K y ω γ ↔ ∀ I : WittMultiIndex dep, indexWeight p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [mem_vanishing_iff_translate, mem_weight_gt_iff]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, coeff_translate_witt, ← not_le, not_imp_not]
theorem vanishing_space_zero : translatedWeightAbove dep K (0 : CoordinateFamily p ι K) ω γ = weightAbove p dep K ω γ := by
  ext Q
  rw [mem_vanishing_iff_translate, translate_witt_zero, AlgHom.id_apply]
theorem mul_mem_vanishing_space (hω : ∀ l, 0 ≤ ω l) {y : CoordinateFamily p ι K} (h :
    Q ∈ translatedWeightAbove dep K y ω γ) (R : CoordPolynomial K dep) :
    Q * R ∈ translatedWeightAbove dep K y ω γ := by
  rw [mem_vanishing_iff_translate, map_mul, ← add_zero γ]
  exact mul_mem_weight_gt_of_gt_ge (mem_vanishing_iff_translate.1 h) (mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a)
theorem diff_mem_vanishing_space {y : CoordinateFamily p ι K} (I : WittMultiIndex dep) (h : Q ∈ translatedWeightAbove dep K y ω γ) :
    D p K I Q ∈ translatedWeightAbove dep K y ω (γ - indexWeight p ω I) := by
  rw [mem_vanishing_iff_translate, translate_witt_diff]
  refine mem_weight_gt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_mem_diff_support ha ω
  linarith [mem_weight_gt_iff.1 (mem_vanishing_iff_translate.1 h) b hb]

private theorem vanishing_le_of_truncate_eq {y y' : CoordinateFamily p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translatedWeightAbove dep K y ω γ ≤ translatedWeightAbove dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : CoordinateFamily p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : translateWitt dep K y' = translateWitt dep K (δ + y) := by
    refine translate_witt_eq_of_truncate_eq fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [mem_vanishing_iff_translate, hδ, translate_witt_add]
  refine mem_weight_gt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_eq_of_mem_translate_support (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (mem_weight_gt_iff.1 (mem_vanishing_iff_translate.1 hQ) b hb).trans_eq e.symm

theorem vanishing_eq_of_truncate_eq {y y' : CoordinateFamily p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translatedWeightAbove dep K y ω γ = translatedWeightAbove dep K y' ω γ := by
  exact le_antisymm (vanishing_le_of_truncate_eq h) (vanishing_le_of_truncate_eq fun l hl => (h l hl).symm)
theorem mem_vanishing_of_weight_split {y : CoordinateFamily p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ translatedWeightAbove dep K y ω (γ + γ')) (h' : Q ∈ weightBelow p dep K ω₂ γ') : Q ∈ translatedWeightAbove dep K y ω₁ γ := by
  refine mem_vanishing_iff_translate.2 (mem_weight_gt_iff.2 fun a ha => ?_)
  have h1 : γ + γ' < indexWeight p ω a := mem_weight_gt_iff.1 (mem_vanishing_iff_translate.1 h) a ha
  have h2 : indexWeight p ω₂ a < γ' := mem_weight_lt_iff.1 (translate_mem_weight_lt h₂ y h') a ha
  have h3 : indexWeight p ω a ≤ indexWeight p ω₁ a + indexWeight p ω₂ a := (indexWeight_mono hω a).trans_eq
      (index_weight_add_weights ω₁ ω₂ a)
  linarith

variable (p) in
def scaledCoordWeight (n : ℕ) (T : Finset ι) (v : CoordIndex dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem scaled_weight_eq_index_weight_mul {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    (Finsupp.weight (scaledCoordWeight p n T) a : ℝ) * p = indexWeight p (indicatorWeight2 T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [index_weight_zero]
  | add a b ha hb => rw [map_add, multiIndexWeight_add, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := prime_cast_pos.ne'
    rw [Finsupp.weight_single, multiIndexWeight_single, scaledCoordWeight, indicatorWeight2, coordWeight, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def weightFiltration (n : ℕ) (T : Finset ι) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) :=
    WittAuxiliary.weightFiltration2 K fun v => (scaledCoordWeight p n T v : ℤ)

variable (dep K) in
def vanishingFiltration (n : ℕ) (T : Finset ι) (y : CoordinateFamily p ι K) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F x := ((WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v :
      ℤ)).F x).comap (translateWitt dep K y : CoordPolynomial K dep →+* CoordPolynomial K dep).toAddMonoidHom
  one := by simpa using (WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem witt_variables_coeff_eq_X (l : ι) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem scaled_coord_weight_eq_mul (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (scaledCoordWeight p n T (⟨(l, j), hj⟩ : CoordIndex dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [scaledCoordWeight, hl, pow_add, mul_comm]
  · simp [scaledCoordWeight, hl]

theorem genericWitt_degreeBound {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K n T) (if l ∈ T then (p : ℤ) ^ (n -
        dep l) else 0) m (wittVariables p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [witt_variables_coeff_eq_X l hj, ← scaled_coord_weight_eq_mul n T l hj]
    exact WittAuxiliary.X_mem_weightFiltration (fun v => (scaledCoordWeight p n T v : ℤ)) _
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem translate_sub_const_coeff (y : CoordinateFamily p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    translateWitt dep K y ((wittVariables p dep K l - CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l).coeff j) =
        X (⟨(l, j), hj⟩ : CoordIndex dep) := by
  have hC : WittVector.map (translateWitt dep K y : CoordPolynomial K dep →+* CoordPolynomial K dep)
      (CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l) =
      CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l := by
    ext1 i
    simp only [CoordinateFamily.map, WittVector.map_coeff]
    exact (translateWitt dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (translateWitt dep K y :
      CoordPolynomial K dep →+* CoordPolynomial K dep) (wittVariables p dep K l)) =
      WittVector.truncate (dep l) (CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l + wittVariables p dep K l) :=
    truncate_map_ev_genericWitt (CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y + wittVariables p dep K) l
  have hTruncateMap : WittVector.truncate (dep l) (WittVector.map (translateWitt dep K y :
      CoordPolynomial K dep →+* CoordPolynomial K dep)
      (wittVariables p dep K l - CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l)) =
          WittVector.truncate (dep l) (wittVariables p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) hTruncateMap
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, witt_variables_coeff_eq_X l hj] at hj'
  exact hj'

theorem sub_const_vanishing_degree_bound {n : ℕ} (T : Finset ι) (y : CoordinateFamily p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (wittVariables p dep K l - CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(scaledCoordWeight p n T (⟨(l, j), hj⟩ : CoordIndex dep) : ℤ) := by
    rw [scaled_coord_weight_eq_mul]
    split_ifs <;> ring
  have hX := WittAuxiliary.X_mem_weightFiltration (R := K) (fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change translateWitt dep K y _ ∈ (WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).F _
  rw [translate_sub_const_coeff y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem int_weight_eq_sum_slot_degree (g : ι → ℤ) (a : WittMultiIndex dep) :
    Finsupp.weight (fun v : CoordIndex dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (slotDegree p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [slot_degree_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slot_degree_add]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [slot_degree_single, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [slot_degree_single, ite_eq_right hl.symm]; simp
    · simp

theorem ev_mem_filtration_of_slot_bound {S : Type} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (slotDegree p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.aeval_mem_of_weight_le hm hK (fun v : CoordIndex dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [int_weight_eq_sum_slot_degree]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem finite_bounded_weight_space (N : ℝ) : Module.Finite K (truncatedSpace p dep K N) := by
  have hfin : {a : WittMultiIndex dep | indexWeight p 1 a < N}.Finite :=
    (finite_index_weight_le (p := p) N).subset fun a (ha : indexWeight p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : WittMultiIndex dep | indexWeight p 1 a < N})

instance (N : ℝ) : Module.Finite K (truncatedSpace p dep K N) := finite_bounded_weight_space N

variable (p dep K) in
def boundedCoannihilator (N : ℝ) (b : Submodule K (TruncatedDual p dep K N)) : Submodule K (CoordPolynomial K dep) :=
  b.dualCoannihilator.map (truncatedSpace p dep K N).subtype

theorem bounded_coannihilator_annihilator (M : Submodule K (CoordPolynomial K dep)) : boundedCoannihilator p dep K N
    (truncatedAnnihilator p dep K N M) = M ⊓ truncatedSpace p dep K N := by
  rw [boundedCoannihilator, truncatedAnnihilator, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem bounded_coannihilator_sup (a b : Submodule K (TruncatedDual p dep K N)) : boundedCoannihilator p dep K N (a ⊔ b) =
    boundedCoannihilator p dep K N a ⊓ boundedCoannihilator p dep K N b := by
  rw [boundedCoannihilator, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (truncatedSpace p dep K N).injective_subtype]
  rfl

private theorem dual_coannihilator_inf {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem bounded_coannihilator_inf (a b : Submodule K (TruncatedDual p dep K N)) : boundedCoannihilator p dep K N (a ⊓ b) =
    boundedCoannihilator p dep K N a ⊔ boundedCoannihilator p dep K N b := by
  rw [boundedCoannihilator, dual_coannihilator_inf, Submodule.map_sup]
  rfl
theorem le_iff_bounded_coannihilator_le {a b : Submodule K (TruncatedDual p dep K N)} : a ≤ b ↔
    boundedCoannihilator p dep K N b ≤ boundedCoannihilator p dep K N a := by
  rw [boundedCoannihilator, boundedCoannihilator, Submodule.map_le_map_iff_of_injective (truncatedSpace p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem finite_bounded_coannihilator (b : Submodule K (TruncatedDual p dep K N)) : Module.Finite K
    (boundedCoannihilator p dep K N b) :=
  Module.Finite.map _ _

private theorem finrank_add_bounded_coannihilator (b : Submodule K (TruncatedDual p dep K N)) :
    Module.finrank K b + Module.finrank K (boundedCoannihilator p dep K N b) = Module.finrank K (truncatedSpace p dep K N) := by
  rw [boundedCoannihilator, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrank_add_le_sup_of_disjoint {a b : Submodule K (TruncatedDual p dep K N)} {M :
    Submodule K (CoordPolynomial K dep)} (hb : M ≤ boundedCoannihilator p dep K N b)
    (ha : Disjoint M (boundedCoannihilator p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_bounded_coannihilator b
  have := finite_bounded_coannihilator (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ boundedCoannihilator p dep K N (a ⊔ b) ≤ boundedCoannihilator p dep K N b :=
      sup_le hb (le_iff_bounded_coannihilator_le.1 le_sup_right)
  have hdis : M ⊓ boundedCoannihilator p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (le_iff_bounded_coannihilator_le.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (boundedCoannihilator p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_add_bounded_coannihilator b
  have h4 := finrank_add_bounded_coannihilator (a ⊔ b)
  omega

private theorem exists_nat_weights_for_weight_gt [DecidableEq ι] (γ : ℝ) : ∃ (w : CoordIndex dep → ℕ) (s : ℕ),
    ∀ Q : CoordPolynomial K dep, Q ∈ weightAbove p dep K 1 γ ↔ WittAuxiliary.WeightedOrderAtLeast w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have hUnivEqOne : indicatorWeight2 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨scaledCoordWeight p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := scaled_weight_eq_index_weight_mul (p := p) hn Finset.univ a
  rw [hUnivEqOne] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ prime_cast_pos, hw,
    mul_lt_mul_iff_left₀ (pow_pos prime_cast_pos n)]
  rfl

theorem mem_vanishing_of_mul_of_ev_ne_zero [DecidableEq ι] {y : CoordinateFamily p ι K} {F Q : CoordPolynomial K dep}
    {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ translatedWeightAbove dep K y 1 γ) : Q ∈ translatedWeightAbove dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := exists_nat_weights_for_weight_gt (p := p) (dep := dep) (K := K) γ
  rw [mem_vanishing_iff_translate, hw] at h ⊢
  rw [map_mul] at h
  refine h.of_const_mul_error ?_
  have hc : constantCoeff (translateWitt dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, coeff_translate_witt, D_zero, Module.End.one_apply]
  rwa [hc]
end field

end AuxiliaryTheory.CoordinateModels.WittPolynomials
