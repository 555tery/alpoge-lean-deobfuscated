import RationalAbc.LocalEstimate.Translation

/-!
# Strict weight bounds at a point

Multiplication adds lower bounds, including a strict bound on one factor.
Translation preserves an upper bound for nonnegative slot weights. A translated
lower bound only depends on the truncated coordinates in slots of nonzero weight.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
  {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : WittCoordinatePolynomial K dep}

-- The strict support tests require no primality assumption.
-- Project 11 · P.M28137 · lines 91–91 · adapted
omit [Fact p.Prime] in
theorem mem_weightBelow_iff : Q ∈ weightBelow p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a < γ := Iff.rfl

-- Project 11 · P.M28137 · lines 93–93 · adapted
omit [Fact p.Prime] in
theorem mem_weightAbove_iff : Q ∈ weightAbove p dep K ω γ ↔ ∀ a ∈ Q.support, γ < indexWeight p ω a := Iff.rfl

-- Project 11 · P.M28137 · lines 109–116
theorem mul_mem_weightAtLeast (h : Q ∈ weightAtLeast p dep K ω γ)
    (h' : R ∈ weightAtLeast p dep K ω γ') : Q * R ∈ weightAtLeast p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_product ha
  exact (add_le_add (mem_weightAtLeast_iff.1 h b hb) (mem_weightAtLeast_iff.1 h' c hc)).trans_eq (indexWeight_add ω b c).symm

theorem mul_mem_weightAbove (h : Q ∈ weightAbove p dep K ω γ)
    (h' : R ∈ weightAtLeast p dep K ω γ') : Q * R ∈ weightAbove p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_product ha
  exact (add_lt_add_of_lt_of_le (mem_weightAbove_iff.1 h b hb) (mem_weightAtLeast_iff.1 h' c hc)).trans_eq
    (indexWeight_add ω b c).symm

-- Project 11 · P.M28137 · lines 135–142
theorem pow_mem_weightAtLeast (h : Q ∈ weightAtLeast p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightAtLeast p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightAtLeast_iff.2 fun a ha => (Membership.weight_of_one ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtLeast ih h

variable [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M28137 · lines 161–179
private theorem weight_le_of_mem_support_translate (hω : ∀ l, 0 ≤ ω l)
    {y : WittFamily p ι K} {a : WittMultiIndex dep} (ha : a ∈ (translateWitt dep K y Q).support) :
    ∃ b ∈ Q.support, indexWeight p ω a ≤ indexWeight p ω b := by
  obtain ⟨b, hb, e, -⟩ := support_translate ha
  refine ⟨b, hb, ?_⟩
  rw [indexWeight_eq_sum, indexWeight_eq_sum]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (slotDegree p a l : ℝ) ≤ slotDegree p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  gcongr

private theorem weight_eq_of_mem_support_translate {y : WittFamily p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : WittMultiIndex dep}
    (ha : a ∈ (translateWitt dep K y Q).support) : ∃ b ∈ Q.support, indexWeight p ω a = indexWeight p ω b := by
  obtain ⟨b, hb, -, e⟩ := support_translate ha
  refine ⟨b, hb, ?_⟩
  rw [indexWeight_eq_sum, indexWeight_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

-- Project 11 · P.M28137 · lines 189–195
theorem translate_mem_weightBelow (hω : ∀ l, 0 ≤ ω l) (y : WittFamily p ι K)
    (h : Q ∈ weightBelow p dep K ω γ) : translateWitt dep K y Q ∈ weightBelow p dep K ω γ := by
  refine mem_weightBelow_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_le_of_mem_support_translate hω ha
  exact e.trans_lt (mem_weightBelow_iff.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in

theorem mem_translatedWeightAbove_iff {y : WittFamily p ι K} :
    Q ∈ translatedWeightAbove dep K y ω γ ↔ translateWitt dep K y Q ∈ weightAbove p dep K ω γ := Iff.rfl

-- Project 11 · P.M28137 · lines 197–208 · adapted
omit [Fintype ι] [DecidableEq ι] in
theorem mem_translatedWeightAbove_iff_vanish {y : WittFamily p ι K} :
    Q ∈ translatedWeightAbove dep K y ω γ ↔
      ∀ I : WittMultiIndex dep, indexWeight p ω I ≤ γ → evalWitt K dep y (wittDerivative p K I Q) = 0 := by
  rw [mem_translatedWeightAbove_iff, mem_weightAbove_iff]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, coeff_translate, ← not_le, not_imp_not]

omit [Fintype ι] [DecidableEq ι] in
theorem translatedWeightAbove_zero : translatedWeightAbove dep K (0 : WittFamily p ι K) ω γ = weightAbove p dep K ω γ := by
  ext Q
  rw [mem_translatedWeightAbove_iff, translate_zero, AlgHom.id_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem mul_mem_translatedWeightAbove (hω : ∀ l, 0 ≤ ω l) {y : WittFamily p ι K}
    (h : Q ∈ translatedWeightAbove dep K y ω γ) (R : WittCoordinatePolynomial K dep) :
    Q * R ∈ translatedWeightAbove dep K y ω γ := by
  rw [mem_translatedWeightAbove_iff, map_mul, ← add_zero γ]
  exact mul_mem_weightAbove (mem_translatedWeightAbove_iff.1 h) (mem_weightAtLeast_iff.2 fun a _ => indexWeight_nonneg hω a)

-- Project 11 · P.M28137 · lines 216–235
private theorem translatedWeightAbove_le {y y' : WittFamily p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translatedWeightAbove dep K y ω γ ≤ translatedWeightAbove dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : WittFamily p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : translateWitt dep K y' = translateWitt dep K (δ + y) := by
    refine translate_congr fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [mem_translatedWeightAbove_iff, hδ, translate_add]
  refine mem_weightAbove_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_eq_of_mem_support_translate (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (mem_weightAbove_iff.1 (mem_translatedWeightAbove_iff.1 hQ) b hb).trans_eq e.symm

theorem translatedWeightAbove_eq {y y' : WittFamily p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translatedWeightAbove dep K y ω γ = translatedWeightAbove dep K y' ω γ := by
  exact le_antisymm (translatedWeightAbove_le h) (translatedWeightAbove_le fun l hl => (h l hl).symm)

end RationalAbcReading.LocalEstimate
