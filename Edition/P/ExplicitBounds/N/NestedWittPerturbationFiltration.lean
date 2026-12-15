/- Reading edition
Relates integer perturbation weights to normalized Witt index weights and constructs a
monotone filtration controlling perturbation support and coefficient weights in nested
polynomial rings.
-/

import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittConstructions
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittSubstitution

section Weight
variable (p : ℕ)

def pWeight {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) : ℤ :=
  Finsupp.weight (fun v : CoordIndex dep => (p : ℤ) ^ v.1.2) a

theorem pWeight_add {ι : Type} {dep : ι → ℕ} (a b : WittMultiIndex dep) :
    pWeight p (a + b) = pWeight p a + pWeight p b := map_add _ _ _

theorem pWeight_zero {ι : Type} {dep : ι → ℕ} : pWeight p (0 : WittMultiIndex dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem indexWeight_mul_pow2 {ι : Type} (n : ℕ) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ n = p * (pWeight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, pWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, coordWeight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem indexWeight_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) (k : ℝ) :
    indexWeight p 1 a ≤ k ↔ (pWeight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := indexWeight_mul_pow2 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (pWeight p a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem_weightAtMost_zero {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  classical
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def levelSubgroup (x : ℤ) : AddSubgroup (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ =>
    n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J) ∧
    (x < pWeight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem C_C_mem_level_of_nonneg {h : CoordPolynomial K fun _ : Φ => n} (hh : h ∈ weightAtMost p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ =>
        n) ∈ levelSubgroup p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · rw [coeff_C]
    split_ifs with ha
    · subst hIndexJ ha
      refine ⟨by simpa [indexWeight] using hh, fun h => ?_⟩
      rw [pWeight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem map_C_mem_level_zero {P : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) :
    (MvPolynomial.map C P : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι =>
        n) fun _ : κ => n) ∈ levelSubgroup p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [pWeight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem C_X_mem_level (v : CoordIndex fun _ : ι => n) :
    (C (X v) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ levelSubgroup p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [indexWeight] using C_mem_weightAtMost_zero p (1 : K),
        fun h => absurd h (by subst ha; simp [pWeight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def levelFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ =>
    n) fun _ : ι => n) fun _ : κ => n) where
  F := levelSubgroup p n N
  one := by simpa using C_C_mem_level_of_nonneg (ι := ι) (κ := κ) (N := N) (C_mem_weightAtMost_zero p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hIndexJ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_weightAtMost (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← multiIndexWeight_add, hIndexJ] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, pWeight_add] at h
      rcases lt_or_ge x (pWeight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem levelFiltration_monotone : Monotone (levelFiltration (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMap_mem_filtration_zero3 (c : K) :
    algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (levelFiltration p n N).F 0 := by
  have : algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact C_C_mem_level_of_nonneg (C_mem_weightAtMost_zero p c) le_rfl

theorem pow_mem_filtration_zero2 {S : Type} [CommRing S] (Ψ : WittAuxiliary.Filtration2 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end WittSubstitution
end ArithBounds.ProjectiveEstimates.WittConstructions
