/- Reading edition
Duplicate development of coefficientwise filtrations and weighted Witt degree estimates,
culminating in an iteration argument that produces approximate fixed points of nonlinear
Witt vector substitution systems.
-/

import P.Vojta.W.WittHenselLiftAndHomogeneousClearing

section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section CommRingLemmas
variable {σ S : Type} [CommRing S]

def coeffwiseFiltration (Φ : WittAuxiliary.Filtration2 S) (w : (σ →₀ ℕ) →+ ℤ) : WittAuxiliary.Filtration2 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mem_weighted_filtration_iff {Φ : WittAuxiliary.Filtration2 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (coeffwiseFiltration Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem weightedFiltration_mono3 {Φ : WittAuxiliary.Filtration2 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (coeffwiseFiltration Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mem_weighted_filtration_iff.1 hP) J)

variable (S) in
def trivialFiltration : WittAuxiliary.Filtration2 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem mem_trivialFiltration_iff {x : ℤ} {a : S} : a ∈ (trivialFiltration S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem trivialFiltration_mono : Monotone (trivialFiltration S).F := fun x y h a ha => by
  rw [mem_trivialFiltration_iff] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end CommRingLemmas

section FilteredWittVectors
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittAuxiliary.Filtration2 R} {m : ℕ}

theorem hasWittDegreeBound_monomial_prod (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WittAuxiliary.HasWittDegreeBound F (γ v) m (z v))
    (d : σ →₀ ℕ) : WittAuxiliary.HasWittDegreeBound F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittAuxiliary.HasWittDegreeBound.one2 : WittAuxiliary.HasWittDegreeBound F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem hasWittDegreeBound_pow_sub_pow {z z' : WittVector p R} {γ δ : ℤ} (hz : WittAuxiliary.HasWittDegreeBound F γ m z)
    (hz' : WittAuxiliary.HasWittDegreeBound F γ m z') (hd : WittAuxiliary.HasWittDegreeBound F (δ + γ) m (z - z')) (k : ℕ) :
    WittAuxiliary.HasWittDegreeBound F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WittAuxiliary.HasWittDegreeBound.topPath
  rw [← geom_sum₂_mul]
  refine ((WittAuxiliary.HasWittDegreeBound.sum2 (γ := k * γ) fun i hi => ?_).mul hd).of_eq2 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).of_eq2 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem hasWittDegreeBound_monomial_prod_sub (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittAuxiliary.HasWittDegreeBound F (γ v) m (z v)) (hz' : ∀ v, WittAuxiliary.HasWittDegreeBound F (γ v) m (z' v))
    (hd : ∀ v, WittAuxiliary.HasWittDegreeBound F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittAuxiliary.HasWittDegreeBound F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WittAuxiliary.HasWittDegreeBound.topPath
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).of_eq2 (by ring)).add
      (((hasWittDegreeBound_pow_sub_pow (hz v) (hz' v) (hd v) k).mul (hasWittDegreeBound_monomial_prod z' γ hz' b)).of_eq2 (by ring))

end FilteredWittVectors

section weights
variable {κ : Type} {dep : κ → ℕ}

def perturbationWeight (p : ℕ) (dep : κ → ℕ) : WittMultiIndex dep →+ ℤ :=
  Finsupp.weight fun v : CoordIndex dep => (p : ℤ) ^ v.1.2

theorem perturbationWeight_eq_sum_slotDegree (p : ℕ) [Fintype κ] [DecidableEq κ] (J : WittMultiIndex dep) :
    perturbationWeight p dep J = ∑ l, (slotDegree p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [slotDegree, map_add, Nat.cast_add]
  | single v k =>
    rw [perturbationWeight, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [slotDegree, Finsupp.weight_single]
    · intro l _ hl
      simp [slotDegree, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem indexWeight_eq_weight_div_pow {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : WittMultiIndex fun _ : κ => m + 1) : indexWeight p 1 J = (perturbationWeight p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight_eq_sum, perturbationWeight_eq_sum_slotDegree]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem weight_sumElim {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem hasWittDegreeBound_map_C {σ : Type} (Φ : WittAuxiliary.Filtration2 S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : WittAuxiliary.HasWittDegreeBound Φ γ m a) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mem_weighted_filtration_iff]
  intro J
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem hasWittDegreeBound_trivialFiltration {m : ℕ} (a : WittVector p S) : WittAuxiliary.HasWittDegreeBound (trivialFiltration S) 0 m a := fun j _ => by
  rw [mem_trivialFiltration_iff]; left; simp

omit [Fact p.Prime] in
theorem X_mem_coeffwiseFiltration {σ : Type} {Φ : WittAuxiliary.Filtration2 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (coeffwiseFiltration Φ w).F x := by
  classical
  rw [mem_weighted_filtration_iff]
  intro J
  rw [coeff_X]
  split_ifs with hIndexJ
  · subst hIndexJ; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem X_mem_scaled_coeffwiseFiltration {κ : Type} {dep : κ → ℕ} (Φ : WittAuxiliary.Filtration2 S) (k : ℤ) (v : CoordIndex dep) :
    (X v : CoordPolynomial S dep) ∈ (coeffwiseFiltration Φ (k • perturbationWeight p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  X_mem_coeffwiseFiltration v (by simp [perturbationWeight, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem hasWittDegreeBound_wittVariables {κ : Type} {dep : κ → ℕ} (Φ : WittAuxiliary.Filtration2 S) (k : ℤ) (m : ℕ) (l : κ) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration Φ (k • perturbationWeight p dep)) (-k) m (wittVariables p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : CoordIndex dep) : MvPolynomial (CoordIndex dep) S) else 0) ∈
    (coeffwiseFiltration Φ (k • perturbationWeight p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact X_mem_scaled_coeffwiseFiltration Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section FintypeLemmas
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem support_condition_weight_bounds {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem two_le_total_of_left_var {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end FintypeLemmas

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def fixedPointMap (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1)) (i : ν) : WittVector p (CoordPolynomial S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i)

theorem fixedPointMap_preserves_bounds [Fintype ν] [Fintype κ] {Φ : WittAuxiliary.Filtration2 S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WittAuxiliary.HasWittDegreeBound Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration Φ ((2 * c : ℤ) • perturbationWeight p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration Φ ((2 * c : ℤ) • perturbationWeight p fun _ : κ => m + 1)) (-c) m
        (fixedPointMap m N η i) ∧
      WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-1) m
          (fixedPointMap m N η i) := by
  rw [fixedPointMap, eval₂_eq]
  constructor
  · have hz : ∀ v, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration Φ ((2 * c : ℤ) • perturbationWeight p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (wittVariables p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact hasWittDegreeBound_wittVariables Φ (2 * c) m l
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun d hd => ?_
    refine ((hasWittDegreeBound_map_C Φ _ (hN i d)).mul (hasWittDegreeBound_monomial_prod _ _ hz d)).mono (weightedFiltration_mono3 hΦ _) ?_
    rw [weight_sumElim]
    have h2 := (support_condition_weight_bounds (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (wittVariables p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using hasWittDegreeBound_wittVariables (trivialFiltration S) 1 m l
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun d hd => ?_
    refine ((hasWittDegreeBound_map_C (trivialFiltration S) _ (hasWittDegreeBound_trivialFiltration (m := m) ((N i).coeff d))).mul
      (hasWittDegreeBound_monomial_prod _ _ hz d)).mono (weightedFiltration_mono3 trivialFiltration_mono _) ?_
    rw [weight_sumElim]
    have h1 := (support_condition_weight_bounds (hsupp i d hd)).2
    linarith

theorem fixedPointMap_contracts [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-1) m (η i))
    (hEtaPrime3 : ∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (fixedPointMap m N η i - fixedPointMap m N η' i) := by
  rw [fixedPointMap, fixedPointMap, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (wittVariables p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (wittVariables p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hVMem => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hVMem)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittAuxiliary.HasWittDegreeBound.topPath
  · push Not at hA
    have hz : ∀ ζ : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1),
        (∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (wittVariables p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using hasWittDegreeBound_wittVariables (trivialFiltration S) 1 m l
    have hAllV : ∀ v, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (wittVariables p _ S) v - Sum.elim η' (wittVariables p _ S) v) := by
      rintro (l | l)
      · exact (hd l).of_eq2 (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WittAuxiliary.HasWittDegreeBound.topPath
    refine ((hasWittDegreeBound_map_C (trivialFiltration S) _ (hasWittDegreeBound_trivialFiltration (m := m) ((N i).coeff d))).mul
      (hasWittDegreeBound_monomial_prod_sub _ _ _ _ (hz η hη) (hz η' hEtaPrime3) hAllV d)).mono (weightedFiltration_mono3 trivialFiltration_mono _) ?_
    rw [weight_sumElim]
    have h2 := two_le_total_of_left_var (hsupp i d hd') hA
    linarith

end iteration

theorem approx_fixed_point_exists : ApproxFixedPointExists := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (fixedPointMap m N)^[n + 1] 0 = fixedPointMap m N ((fixedPointMap m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration Φ ((2 * c : ℤ) • perturbationWeight p fun _ : κ => m + 1)) (-c) m
        ((fixedPointMap m N)^[r] 0 i) ∧
      WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1)) (-1) m
        ((fixedPointMap m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WittAuxiliary.HasWittDegreeBound.topPath, WittAuxiliary.HasWittDegreeBound.topPath⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact fixedPointMap_preserves_bounds hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (trivialFiltration S) (perturbationWeight p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((fixedPointMap m N)^[r + 1] 0 i - (fixedPointMap m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := fixedPointMap_contracts hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.of_eq2 (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hPPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(fixedPointMap m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mem_weighted_filtration_iff.1 ((good (t * p ^ m) i).2 j hj)
    rw [weightAtLeast, mem_restrictSupport_iff]
    intro J hIndexJ
    rcases mem_trivialFiltration_iff.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ indexWeight p 1 J
      rw [indexWeight_eq_weight_div_pow, div_le_div_iff_of_pos_right hPPowPos]
      have h1 : (p : ℤ) ^ j ≤ perturbationWeight p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hIndexJ)
  · intro J
    refine hΦ ?_ (mem_weighted_filtration_iff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, perturbationWeight_eq_sum_slotDegree]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((fixedPointMap m N)^[t * p ^ m] 0)
        (wittVariables p (fun _ : κ => m + 1) S)) (N i) = (fixedPointMap m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mem_weighted_filtration_iff.1 ((diff (t * p ^ m) i).neg2 j hj)
    rw [weightAtLeast, mem_restrictSupport_iff]
    intro J hIndexJ
    rcases mem_trivialFiltration_iff.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ indexWeight p 1 J
      rw [indexWeight_eq_weight_div_pow, le_div_iff₀ hPPowPos]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ perturbationWeight p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hIndexJ)

end ArithmeticCore.V.WittConstruction
