/- Reading edition
Collects monotonicity and inclusion facts for weight-bounded polynomial submodules and
shows that evaluating monomials at families with filtered degree bounds lands in
weight-bounded or translated weight-above submodules.
-/

module
public import P.CoordinateModels.S.SevenSlotLocalJetDecomposition

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : CoordPolynomial K dep}

theorem relax_weight_bound (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weightAtMost p dep K ω' γ) : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => ((indexWeight_mono hω a).trans (mem_weightAtMost_iff.1 h a ha)).trans hγ

theorem weightBelow_anti_mono (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weightBelow p dep K ω' γ) : Q ∈ weightBelow p dep K ω γ' :=
  mem_weight_lt_iff.2 fun a ha => ((indexWeight_mono hω a).trans_lt (mem_weight_lt_iff.1 h a ha)).trans_le hγ

theorem mem_weightAtMost_of_below (h : Q ∈ weightBelow p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weight_lt_iff.1 h a ha).le

theorem exactWeight_implies_upper_bound (h : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).le

theorem mem_weightAtLeast_of_exact (h : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtLeast p dep K ω γ :=
  mem_weightedDegGeOne.2 fun a ha => (mem_exactWeight_iff.1 h a ha).ge

theorem mem_weightAbove_of_atLeast (hγ : γ' < γ) (h : Q ∈ weightAtLeast p dep K ω γ) : Q ∈ weightAbove p dep K ω γ' :=
  mem_weight_gt_iff.2 fun a ha => hγ.trans_le (mem_weightedDegGeOne.1 h a ha)

theorem mem_weightAtLeast_zero (hω : ∀ l, 0 ≤ ω l) (Q : CoordPolynomial K dep) : Q ∈ weightAtLeast p dep K ω 0 :=
  mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a

theorem X_mem_exactWeight (ω : ι → ℝ) (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ exactWeight p dep K ω
    (ω v.1.1 * coordWeight p v) :=
  mem_exactWeight_iff.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, indexWeight, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem constant_indexWeight (τ : ℝ) (a : WittMultiIndex dep) : indexWeight p (fun _ => τ) a = τ * indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem indicatorWeight_nonneg (T : Finset ι) (l : ι) : 0 ≤ indicatorWeight2 T l := by
  unfold indicatorWeight2; split_ifs <;> norm_num

theorem indicatorWeight_le_one (T : Finset ι) (l : ι) : indicatorWeight2 T l ≤ (1 : ι → ℝ) l := by
  unfold indicatorWeight2; split_ifs <;> norm_num

theorem indicatorWeight_univ [Fintype ι] : indicatorWeight2 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indicatorWeight2]

omit [Fact p.Prime] in
private theorem weight_natCast (n : ℕ) (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (fun v => (scaledCoordWeight p n T v : ℤ)) a = (Finsupp.weight (scaledCoordWeight p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem weight_neg_natCast (n : ℕ) (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (fun v => -(scaledCoordWeight p n T v : ℤ)) a = -(Finsupp.weight (scaledCoordWeight p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem mem_weightAtMost_of_filtration {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (weightFiltration p dep K n T).F k) :
    Q ∈ weightAtMost p dep K (indicatorWeight2 T) (k * p / (p : ℝ) ^ n) := mem_weightAtMost_iff.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
  rw [weight_natCast] at h1
  have h2 : ((Finsupp.weight (scaledCoordWeight p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← scaled_weight_eq_index_weight_mul hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem translate_mem_weightAtLeast_of_filtration {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : CoordinateFamily p ι K} {k : ℤ}
    (h : Q ∈ (vanishingFiltration dep K n T y).F (-k)) :
    translateWitt dep K y Q ∈ weightAtLeast p dep K (indicatorWeight2 T) (k * p / (p : ℝ) ^ n) := mem_weightedDegGeOne.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
  rw [weight_neg_natCast, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (scaledCoordWeight p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← scaled_weight_eq_index_weight_mul hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem ev_monomial_mem_filtration {S : Type} [CommRing S] [Algebra K S] {Φ : WittAuxiliary.Filtration2 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p (Fin d) S} {g : ℤ} (hz : ∀ l,
        WittAuxiliary.HasWittDegreeBound Φ g m (z l))
    (I : WittMultiIndex (constantDepth d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (slotDegree p I l : ℤ)) :=
  ev_mem_filtration_of_slot_bound Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem cast_weight_sum_eq (g : ℤ) (I : WittMultiIndex (constantDepth d (m + 1))) :
    ((g * ∑ l, (slotDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * indexWeight p 1 I := by
  rw [indexWeight_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem ev_monomial_mem_weightAtMost (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : CoordinateFamily p (Fin d)
    (CoordPolynomial K dep)} {g : ℤ}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) (I :
        WittMultiIndex (constantDepth d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ weightAtMost p dep K (indicatorWeight2 T) (g * indexWeight p 1 I) := by
  rw [← cast_weight_sum_eq]
  exact mem_weightAtMost_of_filtration hn (ev_monomial_mem_filtration (Φ := weightFiltration p dep K (m + 1) T)
      (WittAuxiliary.weightFiltration_monotone _)
    (fun c => WittAuxiliary.C_mem_weightFiltration _ c) hz I c)

theorem ev_mem_degreeSubmodule (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : CoordinateFamily p (Fin d)
    (CoordPolynomial K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) {A :
        CoordPolynomial K (constantDepth d (m + 1))}
    (hA : A ∈ weightAtMost p _ K 1 γ) : ev K _ z A ∈ weightAtMost p dep K (indicatorWeight2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => relax_weight_bound (fun _ => le_rfl) ?_ (ev_monomial_mem_weightAtMost hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (by exact_mod_cast hg)

theorem ev_monomial_mem_translatedAbove (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : CoordinateFamily p ι K}
    {z : CoordinateFamily p (Fin d) (CoordPolynomial K dep)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K (m + 1) T y) (-1) m (z l)) {I :
        WittMultiIndex (constantDepth d (m + 1))} (hI : γ < indexWeight p 1 I) :
    ev K _ z (monomial I 1) ∈ translatedWeightAbove dep K y (indicatorWeight2 T) γ := by
  have h := ev_monomial_mem_filtration (K := K) (Φ := vanishingFiltration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittAuxiliary.weightFiltration_monotone _ hxy hP)
    (fun c => by
      show translateWitt dep K y (algebraMap K _ c) ∈ (WittAuxiliary.weightFiltration2 K _).F 0
      rw [AlgHom.commutes]
      exact WittAuxiliary.C_mem_weightFiltration _ c) hz I 1
  rw [neg_mul] at h
  have h' := translate_mem_weightAtLeast_of_filtration hn h
  rw [cast_weight_sum_eq, Int.cast_one, one_mul] at h'
  exact mem_weightAbove_of_atLeast hI h'
end point

end AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
