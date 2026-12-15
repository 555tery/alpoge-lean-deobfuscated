/- Reading edition
Defines stage polynomials on enlarged coordinate sets and relates their evaluations to
integer point data, with inclusion, congruence and coefficient estimates.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

section lists

private theorem sum_filter_map_eq_sum_ite {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_filter_univ_list_eq_finset {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_filter_map_eq_sum_ite, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem coordinateDepth_le_n (hn : 0 < n) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) : PrimeDefectBounds.defectDepth ι κ φ n s l
    ≤ n := by
  rcases l with m | c | defectIndex | indexPair2 | u <;> simp [PrimeDefectBounds.defectDepth] <;> omega

theorem pieceIndex_mem_stageSet (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : PrimeDefectBounds.PrimeDefects ι κ φ s) ∈ (PrimeDefectBounds.stageSlots κ i : Finset
        (PrimeDefectBounds.PrimeDefects ι κ φ s)) := by
  simp [PrimeDefectBounds.stageSlots]

theorem stageSet_mono {i j : Fin s} (h : j ≤ i) : (PrimeDefectBounds.stageSlots κ j : Finset (PrimeDefectBounds.PrimeDefects ι
    κ φ s)) ⊆ PrimeDefectBounds.stageSlots κ i := by
  intro l hl
  rcases l with m | c | defectIndex | ⟨j', m⟩ | u <;> simp [PrimeDefectBounds.stageSlots] at hl ⊢
  exact hl.trans h

theorem baseSet_subset_stageSet (i : Fin s) : (PrimeDefectBounds.relationSlots κ : Finset (PrimeDefectBounds.PrimeDefects ι κ φ s)) ⊆
    PrimeDefectBounds.stageSlots κ i := by
  intro l hl
  rcases l with m | c | defectIndex | ⟨j', m⟩ | u
      <;> simp [PrimeDefectBounds.stageSlots, PrimeDefectBounds.relationSlots] at hl ⊢

def stagePolynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    PrimeDefectBounds.PrimeDefects ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def primeDefectEvaluation (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_stagePolynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) :
    eval (fun a => w (e.symm a)) (stagePolynomial e ρ u i l) = primeDefectEvaluation ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [stagePolynomial, primeDefectEvaluation] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem gridPoint_coordinate_eq (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (PrimeDefectBounds.tupleGridBound ι n s k + 1)) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) :
    PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = primeDefectEvaluation ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [conicParam, primeDefectEvaluation]; split_ifs <;> rfl)

theorem stageEval_modEq_pointData (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) :
    primeDefectEvaluation ρ u i z l ≡ PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [primeDefectEvaluation, PrimeDefectBounds.evaluationTuple]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem pointData_eq_on_earlier_stage (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) (hl : l ∈ (PrimeDefectBounds.stageSlots κ j :
        Finset (PrimeDefectBounds.PrimeDefects ι κ φ s))) :
    PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inl j)) l = PrimeDefectBounds.evaluationTuple (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [PrimeDefectBounds.stageSlots] at hl; simp [PrimeDefectBounds.evaluationTuple, hl, hl.trans h])

theorem pointData_eq_on_baseSet (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) (hl : l ∈ (PrimeDefectBounds.relationSlots κ : Finset
        (PrimeDefectBounds.PrimeDefects ι κ φ s))) :
    PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u (.inl ()) l = PrimeDefectBounds.evaluationTuple (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [PrimeDefectBounds.relationSlots] at hl <;> rfl

theorem pointData_congruence_of_modEq (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) →
        PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ} (hy :
        PrimeDefectBounds.TupleCongruent p n y' (PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u))
    {v w : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)} {l : PrimeDefectBounds.PrimeDefects ι κ φ s}
    (h : PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u v l = PrimeDefectBounds.evaluationTuple (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ PrimeDefectBounds.defectDepth ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (coordinateDepth_le_n hn l))

end spec

section AuxiliaryResults6

private theorem error_scale_pos {k : ℕ} (hk : 1 ≤ k) : 0 < PrimeDefectBounds.errorScale k := by
  have hkRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold PrimeDefectBounds.errorScale
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hkRealPos 2))

private theorem epsilon_div_sq_le_one {k : ℕ} (hk : 1 ≤ k) : PrimeDefectBounds.errorScale k / (k : ℝ) ^ 2 ≤ 1 := by
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkOne
  rw [div_le_one (by linarith)]
  unfold PrimeDefectBounds.errorScale
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem first_stageCoefficient_le {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : PrimeDefectBounds.stageScale k s 1 ≤
    PrimeDefectBounds.stageScale k s j := by
  have hkRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold PrimeDefectBounds.stageScale
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold PrimeDefectBounds.degreeFactor; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (error_scale_pos hk).le (sq_nonneg _)) (epsilon_div_sq_le_one hk) (by omega)

end AuxiliaryResults6

end ArithBounds.DiscreteRules
