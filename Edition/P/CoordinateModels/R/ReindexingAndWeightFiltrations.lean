/- Reading edition
Develops reindexing of Witt coordinates, relations among weight-bounded submodules, and
monotonicity of the weight and translated filtrations, then bounds weights of evaluations
of polynomials at filtered Witt families.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]

def mapCoordIndex (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (v : CoordIndex depPrime) : CoordIndex dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, depPrime k = dep (φ k))

omit [Fact p.Prime] in
theorem ev_genericWitt_eq_rename : ev K depPrime (fun k => wittVariables p dep K (φ k)) = rename (mapCoordIndex φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have hIndexLtDep : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [ev_X, rename_X, wittVariables, WittVector.coeff_mk, dite_eq_left hIndexLtDep]
  rfl

theorem wittMap_rename_genericWitt (k : κ) :
    WittVector.map (rename (mapCoordIndex φ h) : CoordPolynomial K depPrime →ₐ[K] CoordPolynomial K dep).toRingHom
        (wittVariables p depPrime K k) = wittVariables p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, wittVariables, wittVariables, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < depPrime k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem indexWeight_mapDomain_reindex (ω : ι → ℝ) (a : WittMultiIndex depPrime) :
    indexWeight p ω (Finsupp.mapDomain (mapCoordIndex φ h) a) = indexWeight p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [Finsupp.mapDomain_add, indexWeight, indexWeight, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, indexWeight, indexWeight, Finsupp.weight_single, Finsupp.weight_single]
    simp only [mapCoordIndex, coordWeight, h]

omit [Fact p.Prime] in
theorem rename_mem_weightedSubmodule {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K depPrime} (hQ :
    Q ∈ weightAtMost p depPrime K (fun k => ω (φ k)) γ) :
    rename (mapCoordIndex φ h) Q ∈ weightAtMost p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show indexWeight p ω _ ≤ γ
  rw [indexWeight_mapDomain_reindex]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}

omit [Fact p.Prime] in
theorem multiIndexWeight_single (v : CoordIndex dep) (k : ℕ) : indexWeight p ω (Finsupp.single v k) =
    k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

theorem X_pow_mem_weightedHomog (v : CoordIndex dep) (k : ℕ) : (X v ^ k : CoordPolynomial K dep) ∈
    exactWeight p dep K ω (k * (ω v.1.1 * coordWeight p v)) := by
  classical
  rw [mem_exactWeight_iff, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), multiIndexWeight_single]

theorem exactWeight_implies_upper_bound (hQ : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).le

theorem mem_weightAtLeast_of_exact (hQ : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtLeast p dep K ω γ :=
  mem_weightedDegGeOne.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).ge

theorem mem_weightAbove_of_atLeast (hQ : Q ∈ weightAtLeast p dep K ω γ) (hγ : γ' < γ) : Q ∈ weightAbove p dep K ω γ' :=
  mem_weight_gt_iff.2 fun a ha => hγ.trans_le (mem_weightedDegGeOne.1 hQ a ha)

theorem mem_weightBelow_of_atMost (hQ : Q ∈ weightAtMost p dep K ω γ) (hγ : γ < γ') : Q ∈ weightBelow p dep K ω γ' :=
  mem_weight_lt_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans_lt hγ

theorem mul_mem_weightAbove (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weightAbove p dep K ω γ) (R : CoordPolynomial K dep) :
    Q * R ∈ weightAbove p dep K ω γ := by
  simpa using mul_mem_weight_gt_of_gt_ge hQ (mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a : R ∈ weightAtLeast p dep K ω 0)

theorem mem_weightBelow_of_X_pow_mul {v : CoordIndex dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weightBelow p dep K ω γ) :
    Q ∈ weightBelow p dep K ω (γ - k * (ω v.1.1 * coordWeight p v)) := by
  refine mem_weight_lt_iff.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_weight_lt_iff.1 hQ _ hm
  rw [multiIndexWeight_add, multiIndexWeight_single] at this
  linarith

theorem exists_X_pow_mul_of_support_le {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem indicatorWeight_nonneg [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indicatorWeight2 T l := by
  unfold indicatorWeight2; split_ifs <;> norm_num

theorem indicatorWeight_univ [Fintype ι] [DecidableEq ι] : indicatorWeight2 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indicatorWeight2]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem filtration_mono : Monotone (weightFiltration p dep K n T).F := WittAuxiliary.weightFiltration_monotone _

omit [Fact p.Prime] in
theorem algebraMap_mem_weightFiltration_zero (c : K) : algebraMap K (CoordPolynomial K dep) c ∈
    (weightFiltration p dep K n T).F 0 := WittAuxiliary.C_mem_weightFiltration _ c

theorem translateFiltration_monotone (y : CoordinateFamily p ι K) : Monotone (vanishingFiltration dep K n T y).F :=
  fun _ _ hx _ hQ => WittAuxiliary.weightFiltration_monotone (R := K) (fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)) hx hQ

theorem algebraMap_mem_translateFiltration_zero (y : CoordinateFamily p ι K) (c : K) :
    algebraMap K (CoordPolynomial K dep) c ∈ (vanishingFiltration dep K n T y).F 0 := by
  show translateWitt dep K y (algebraMap K (CoordPolynomial K dep) c) ∈ (WittAuxiliary.weightFiltration2 K fun v :
      CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittAuxiliary.C_mem_weightFiltration _ c

theorem mem_weightAtMost_of_filtration (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (weightFiltration p dep K n T).F x) :
    Q ∈ weightAtMost p dep K (indicatorWeight2 T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 hQ a ha
  rw [WittAuxiliary.weight_nat_cast] at h1
  have h2 : ((Finsupp.weight (scaledCoordWeight p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← scaled_weight_eq_index_weight_mul hn]
  gcongr

theorem translate_mem_weightAtLeast_of_filtration (hn : ∀ l, dep l ≤ n) {y : CoordinateFamily p ι K} {s :
    ℕ} (hQ : Q ∈ (vanishingFiltration dep K n T y).F (-s)) :
    translateWitt dep K y Q ∈ weightAtLeast p dep K (indicatorWeight2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_weightedDegGeOne.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (scaledCoordWeight p n T) a := WittAuxiliary.mem_negWeightFiltration_iff_order.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (scaledCoordWeight p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← scaled_weight_eq_index_weight_mul hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem indexWeight_constantDepth (a : WittMultiIndex fun _ : κ => m + 1) :
    indexWeight p 1 a = (∑ l, slotDegree p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [indexWeight_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem ev_mem_degreeSubmodule (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : CoordinateFamily p κ (CoordPolynomial K dep)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) Finset.univ) c m (z l)) {A :
        CoordPolynomial K fun _ : κ => m + 1}
    (hA : A ∈ weightAtMost p _ K 1 γ) : ev K _ z A ∈ weightAtMost p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := ev_mem_filtration_of_slot_bound (Q := A) (weightFiltration p dep K (m +
      1) Finset.univ) filtration_mono algebraMap_mem_weightFiltration_zero (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_weightAtMost_iff.1 hA a ha
      rw [indexWeight_constantDepth, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := mem_weightAtMost_of_filtration hn h1
  rw [indicatorWeight_univ] at h3
  refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem translate_ev_monomial_mem_weightAtLeast (hn : ∀ l, dep l ≤ m + 1) {y : CoordinateFamily p ι K} {η :
    CoordinateFamily p κ (CoordPolynomial K dep)}
    (hη : ∀ l, WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K (m + 1) T y) (-1) m (η l)) (I :
        WittMultiIndex fun _ : κ => m + 1) :
    translateWitt dep K y (ev K _ η (monomial I 1)) ∈ weightAtLeast p dep K (indicatorWeight2 T) (indexWeight p 1 I) := by
  classical
  rw [indexWeight_constantDepth]
  refine translate_mem_weightAtLeast_of_filtration hn (ev_mem_filtration_of_slot_bound _ (translateFiltration_monotone y)
      (algebraMap_mem_translateFiltration_zero y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
