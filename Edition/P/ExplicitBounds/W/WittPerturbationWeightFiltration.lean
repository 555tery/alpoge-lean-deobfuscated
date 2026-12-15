/- Reading edition
Defines perturbation weights and coefficientwise filtrations, relates total weight to slot
degrees, and establishes filtration bounds for evaluating Witt coordinate monomials.
-/

import P.ExplicitBounds.W.WittPerturbationPrinciples
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section

namespace ArithBounds.WittPerturbations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section wittCoordWeight3

def wittCoordWeight3 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : CoordIndex dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem witt_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    0 ≤ Finsupp.weight (wittCoordWeight3 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [wittCoordWeight3, nsmul_eq_mul]; positivity

theorem one_le_witt_weight_of_ne_zero {ι : Type} {dep : ι → ℕ} {a : WittMultiIndex dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (wittCoordWeight3 p) a := by
  obtain ⟨v, hvMem⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) hvMem)
  · simp only [wittCoordWeight3, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hvMem)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [wittCoordWeight3, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem perturbation_weight_eq_sum_slot_degree {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : WittMultiIndex dep) : Finsupp.weight (wittCoordWeight3 p) J = ∑ l, (slotDegree p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [slotDegree, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [slotDegree, wittCoordWeight3, Finsupp.weight_single]
    · intro l _ hl
      simp [slotDegree, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem index_weight_mul_pow_eq {ι : Type} (n : ℕ) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (wittCoordWeight3 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, wittCoordWeight3, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, coordWeight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem index_weight_le_iff_weight_le_scaled {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) (k : ℝ) :
    indexWeight p 1 a ≤ k ↔ (Finsupp.weight (wittCoordWeight3 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (wittCoordWeight3 p) a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← index_weight_mul_pow_eq, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem mem_weight_at_most_of_mem_filtration2 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : Construction6.TruncWittPoly K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (WittAuxiliary.weightFiltration2 K (wittCoordWeight3 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ weightAtMost p _ K 1 c := by
  refine mem_weightAtMost_iff.2 fun a ha => (index_weight_le_iff_weight_le_scaled hn a c).2 ?_
  exact_mod_cast (WittAuxiliary.mem_weightFiltration_iff.1 hf a ha).trans hx

end wittCoordWeight3

section coeffFiltration
variable {σ S : Type} [CommRing S]

def coeffFiltration (Φ : WittAuxiliary.Filtration2 S) (w : (σ →₀ ℕ) →+ ℤ) : WittAuxiliary.Filtration2 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mem_coeff_filtration_iff2 {Φ : WittAuxiliary.Filtration2 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (coeffFiltration Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem coeff_filtration_mono {Φ : WittAuxiliary.Filtration2 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (coeffFiltration Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((mem_coeff_filtration_iff2.1 hP) J)

theorem const_mem_coeff_filtration {Φ : WittAuxiliary.Filtration2 S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (coeffFiltration Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem X_mem_coeff_filtration {Φ : WittAuxiliary.Filtration2 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (coeffFiltration Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end coeffFiltration

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem agree_iff_truncate_eq {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    Construction6.coeffsAgreeBelow n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem ev_map_const {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_eq (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem ev_witt_variables_monomial_one2 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : WittMultiIndex dep) : ev K dep (wittVariables p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_witt_variables (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_ev_add_witt_variables_eq_ev_D {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : CoordinateFamily p ι B) (R : CoordPolynomial K dep) (I : WittMultiIndex dep) :
    (ev K dep (CoordinateFamily.map (C : B →+* CoordPolynomial B dep) x + wittVariables p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [ev_add_taylor (CoordinateFamily.map C x) (wittVariables p dep B) R (s := insert I (wittAdditionPullback p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [ev_map_const, ev_witt_variables_monomial_one2, coeff_C_mul]
  · intro J _ hJNe
    simp [ev_map_const, ev_witt_variables_monomial_one2, coeff_C_mul, coeff_monomial, hJNe]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem witt_variables_degree_bound_of_X_mem {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ :
    WittAuxiliary.Filtration2 (CoordPolynomial R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : CoordIndex dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (wittVariables p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [wittVariables, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [wittVariables, hj]

omit [Fact p.Prime] in
theorem ev_monomial_one_mem_filtration {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p ι S} {γ : ℤ}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound Φ γ (n - 1) (z l)) (a : WittMultiIndex fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (wittCoordWeight3 p) a) := by
  refine Φ.aeval_mem_of_weight_le hm hK (fun v => γ * wittCoordWeight3 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end ArithBounds.WittPerturbations
