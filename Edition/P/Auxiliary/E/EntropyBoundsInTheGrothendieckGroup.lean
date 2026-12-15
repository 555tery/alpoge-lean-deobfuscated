/- Reading edition
Combines transfer inequalities with binary entropy costs and stable equality in the
Grothendieck group to construct an additive relation with nonpositive excess at zero.
-/

module

public import P.Auxiliary.W.WeightedMatrixTransferCertificates

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel}

def HasEntropyCost (u : EquivariantBasisChanges A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.basicSubs),
    weightLevelSet (LocalModels.productSub U) (generated_sigma_tensor fun j => generated_of_mem (hU j)) = u ∧
        ∑ j, Real.binEntropy (FiniteRankModel.size2 (U j)) = h

theorem HasEntropyCost.topPath : HasEntropyCost (0 : EquivariantBasisChanges A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, empty_class_eq_zero _, by simp⟩

theorem HasEntropyCost.exists_power_series_correction {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
    HasEntropyCost (weightLevelSet U (generated_of_mem hU)) (Real.binEntropy (FiniteRankModel.size2 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, class_eq_of_eventually_eq (constPow_unit_eq U) _ _, by simp⟩

theorem HasEntropyCost.add {u u' : EquivariantBasisChanges A} {h h' : ℝ} (hu : HasEntropyCost u h) (hu' :
    HasEntropyCost u' h') : HasEntropyCost (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', class_eq_of_eventually_eq (sigmaTensor_sum_elim U U') _ _,
    Fintype.sum_sum_type _⟩

theorem HasEntropyCost.shift_nsmul {u : EquivariantBasisChanges A} {h : ℝ} (hu : HasEntropyCost u h) (n : ℕ) :
    HasEntropyCost (n • u) (n * h) := by
  induction n with
  | zero => simpa using HasEntropyCost.topPath
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem PolynomialAction.le_entropy_of_balance {a b u t : EquivariantBasisChanges A} {v h : ℝ} (hab2 :
    PolynomialAction a b v) (hu : HasEntropyCost u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, hPAux⟩ := hab2
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using EquivariantBasisChanges.indicator2 with | _ θ T hT
  obtain ⟨f, hf⟩ := weightLevelSet_eq_iff.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := SubmoduleIterationData.iteration_gain_nonpos ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem nsmul_add_eq_of_add_eq {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem PolynomialAction.le_of_polynomialAction {a b u t c : EquivariantBasisChanges A} {v h : ℝ} (hab2 :
    PolynomialAction a b v) (hu : HasEntropyCost u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := PolynomialAction.refl2 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hab2.shift_nsmul n).add hw).le_entropy_of_balance (t := n • t) (hu.shift_nsmul n) ?_
    have h₁ := nsmul_add_eq_of_add_eq e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev GroundRelation (A : ArithmeticModel) : Type 1 := Algebra.GrothendieckAddGroup (EquivariantBasisChanges A)
abbrev inducedMap : EquivariantBasisChanges A →+ GroundRelation A := Algebra.GrothendieckAddGroup.of

theorem of_eq_iff_exists_add_eq {a b : EquivariantBasisChanges A} : inducedMap a = inducedMap b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (EquivariantBasisChanges A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def HasExcessBound (x : GroundRelation A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, PolynomialAction a b v ∧ HasEntropyCost u h ∧ x = inducedMap b + inducedMap u - (inducedMap a + inducedMap t) ∧ γ ≤ v - h

theorem HasExcessBound.topPath : HasExcessBound (0 : GroundRelation A) 0 := ⟨0, 0, 0, 0, 0, 0, .topPath, .topPath, by simp, by simp⟩

theorem HasExcessBound.add {x y : GroundRelation A} {γ δ : ℝ} (hx : HasExcessBound x γ) (hy : HasExcessBound y δ) :
    HasExcessBound (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem HasExcessBound.shift_nsmul {x : GroundRelation A} {γ : ℝ} (hx : HasExcessBound x γ) (n : ℕ) : HasExcessBound (n • x) (n * γ) := by
  induction n with
  | zero => simpa using HasExcessBound.topPath
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem HasExcessBound.of_polynomialAction {a b : EquivariantBasisChanges A} {v : ℝ} (h : PolynomialAction a b v) :
    HasExcessBound (inducedMap b - inducedMap a) v :=
  ⟨a, b, 0, 0, v, 0, h, .topPath, by simp, by simp⟩

theorem HasExcessBound.remove_basic_tensor {u : EquivariantBasisChanges A} {h : ℝ} (hu : HasEntropyCost u h) :
    HasExcessBound (inducedMap u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .topPath, hu, by simp, by simp⟩

theorem HasExcessBound.neg2 (t : EquivariantBasisChanges A) : HasExcessBound (-inducedMap t) 0 := ⟨0, 0, 0,
    t, 0, 0, .topPath, .topPath, by simp, by simp⟩

theorem HasExcessBound.nonpos_of_zero {γ : ℝ} (h : HasExcessBound (0 : GroundRelation A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, of_eq_iff_exists_add_eq] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.le_of_polynomialAction h₂ e]

end AuxiliaryTheory.GeneratedSubmoduleCone
