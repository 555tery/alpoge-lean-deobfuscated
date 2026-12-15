/- Reading edition
Combines bounds on weights, thresholds, atom counts and constraint supports to prove that
every discrete parameter tuple yields a valid rule system under the size hypotheses.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations
import P.ExplicitBounds.S.SizeAndRoundingMarginEstimates

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable [Size2]

namespace Validity

private theorem atom_count_inf {α : Type} (a b : LatticeExpression α) : atomCount (a ⊓ b) = atomCount a + atomCount b := rfl
private theorem atomCount_atom {α : Type} (a : α) : atomCount (LatticeExpression.atom a) = 1 := rfl
private theorem everyAtom_inf_iff {α : Type} (q : α → Prop) (a b : LatticeExpression α) : (a ⊓ b).everyAtom q ↔ a.everyAtom q ∧
    b.everyAtom q := Iff.rfl

private theorem atom_count_join_expressions2 {α : Type} (x₀ : LatticeExpression α) : ∀ l : List (LatticeExpression α),
    atomCount (LatticeExpression.joinExpressions x₀ l) = atomCount x₀ +
    (l.map atomCount).sum
  | [] => by simp [LatticeExpression.joinExpressions]
  | a :: l => by
    have ih := atom_count_join_expressions2 x₀ l
    simp only [LatticeExpression.joinExpressions] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, atomCount, ih]
    omega

theorem everyAtom_supList {α : Type} {q : α → Prop} (x₀ : LatticeExpression α) (h₀ : x₀.everyAtom q) :
    ∀ l : List (LatticeExpression α), (∀ w ∈ l, w.everyAtom q) → (LatticeExpression.joinExpressions x₀ l).everyAtom q
  | [], _ => by simpa [LatticeExpression.joinExpressions] using h₀
  | a :: l, h => by
    have ih := everyAtom_supList x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [LatticeExpression.joinExpressions] at ih ⊢
    simp only [List.foldr_cons, LatticeExpression.everyAtom]
    exact ⟨h a (by simp), ih⟩

private theorem atomCount_ruleK_le {ι V : Type} (o : V) (r : Rule2 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, atomCount f.P ≤ c) :
    atomCount (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (RulePiece ι V), (∀ f ∈ L, atomCount f.P ≤ c) →
      ((L.map fun f => f.P ⊓ LatticeExpression.atom (Constraint.t o {f.ϖ} (f.g + r.θ))).map atomCount).sum ≤ L.length *
          (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, atom_count_inf, atomCount_atom]
      nlinarith
  unfold Rule2.K
  rw [atom_count_join_expressions2, atomCount_atom]
  exact Nat.add_le_add_left (key r.pl h) 1

private theorem everyAtom_ruleK {ι V : Type} (o : V) (r : Rule2 ι V) (q : Constraint ι V → Prop) (hc : q
    (Constraint.c r.ω r.γ))
    (hAtoms : ∀ f ∈ r.pl, f.P.everyAtom q ∧ q (Constraint.t o {f.ϖ} (f.g + r.θ))) : (r.K o).everyAtom q := by
  unfold Rule2.K
  refine everyAtom_supList (q := q) (LatticeExpression.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (everyAtom_inf_iff q _ _).2 ⟨(hAtoms f hf).1, (hAtoms f hf).2⟩

section size_and_rounding_margin_bounds
variable {k s : ℕ}

private theorem epsilon_pos (hk : 1 ≤ k) : 0 < PrimeDefectBounds.errorScale k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold PrimeDefectBounds.errorScale; positivity

private theorem epsilon_le_one2 (hk : 1 ≤ k) : PrimeDefectBounds.errorScale k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold PrimeDefectBounds.errorScale
  rw [div_le_one (by positivity)]
  nlinarith

private theorem stageCoefficient_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ PrimeDefectBounds.stageScale k s j := by
  have he := epsilon_pos hk
  unfold PrimeDefectBounds.stageScale PrimeDefectBounds.degreeFactor
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

private theorem stageCoefficient_le_one (hk : 1 ≤ k) (j : ℕ) : PrimeDefectBounds.stageScale k s j ≤ 1 := by
  have he0 := epsilon_pos hk
  have he1 := epsilon_le_one2 hk
  have hkReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold PrimeDefectBounds.stageScale PrimeDefectBounds.degreeFactor
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ PrimeDefectBounds.errorScale k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : PrimeDefectBounds.errorScale k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (PrimeDefectBounds.errorScale k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem theta_nonneg2 (hk : 1 ≤ k) : 0 ≤ PrimeDefectBounds.baseMargin k s := by
  unfold PrimeDefectBounds.baseMargin
  exact div_nonneg (mul_nonneg (stageCoefficient_nonneg hk 1) (epsilon_pos hk).le) (by positivity)

theorem theta_le_one (hk : 1 ≤ k) : PrimeDefectBounds.baseMargin k s ≤ 1 := by
  have hkReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold PrimeDefectBounds.baseMargin
  rw [div_le_one (by positivity)]
  have := mul_le_mul (stageCoefficient_le_one (s := s) hk 1) (epsilon_le_one2 hk) (epsilon_pos hk).le zero_le_one
  nlinarith

private theorem stageMargin_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ PrimeDefectBounds.stageMargin k s j :=
  mul_nonneg (by positivity) (theta_nonneg2 hk)

private theorem stageMargin_le_one_add_two_mul (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : PrimeDefectBounds.stageMargin k s j ≤ 1 + 2 * k := by
  unfold PrimeDefectBounds.stageMargin
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := theta_nonneg2 (s := s) hk
  have h3 := theta_le_one (s := s) hk
  nlinarith [mul_nonneg
      (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - PrimeDefectBounds.baseMargin k s)]

private theorem pieceThreshold_le_k (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : PrimeDefectBounds.weightGain k s j G ≤ k :=
    by
  unfold PrimeDefectBounds.weightGain PrimeDefectBounds.rawWeightGain
  have hc := stageCoefficient_le_one (s := s) hk j
  have hc' := stageCoefficient_nonneg (s := s) hk (j - 1)
  have hθ := theta_nonneg2 (s := s) hk
  have hGNonneg : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hGLeK : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith
      [mul_nonneg hGNonneg
          (by linarith : (0 : ℝ) ≤ 2 * PrimeDefectBounds.stageScale k s
              (j - 1) + 4 * PrimeDefectBounds.baseMargin k s),
    mul_le_mul_of_nonneg_left hc hGNonneg]

private theorem ruleThreshold_nonneg (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ PrimeDefectBounds.stageWeightThreshold k s j
    γ' := by
  unfold PrimeDefectBounds.stageWeightThreshold
  have := mul_nonneg (stageCoefficient_nonneg (s := s) hk j) hγ
  have := stageMargin_nonneg (s := s) hk j
  have := theta_nonneg2 (s := s) hk
  linarith

private theorem ruleThreshold_le_quadratic (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤
    (k : ℝ) ^ 2) :
    PrimeDefectBounds.stageWeightThreshold k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold PrimeDefectBounds.stageWeightThreshold
  have := mul_le_mul (stageCoefficient_le_one (s := s) hk j) hγ' hγ zero_le_one
  have := stageMargin_le_one_add_two_mul hk hs j
  have := theta_le_one (s := s) hk
  linarith

private theorem atomCount_growth_step (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) *
    (W + G + 3) := by
  nlinarith

end size_and_rounding_margin_bounds


section IndexFamilies2
variable {ι V : Type}
private theorem withinBounds_t_iff (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (Constraint.t z T θ : Constraint ι V).withinBounds R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
private theorem withinBounds_c_iff (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (Constraint.c ω γ : Constraint ι V).withinBounds R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R :=
        Iff.rfl
private theorem supportedOn_c (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (Constraint.c ω γ : Constraint ι V).Support2 A := trivial
end IndexFamilies2

section tupleRuleSystem
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private def smallVertices (ι : Type) (s B : ℕ) : Set (PrimeDefectBounds.PointBounds2 ι s B) := {v | ∀ i, v ≠ .inr (.inl
    i)}

private def Good (ι κ φ : Type) (s B k : ℕ) (a : Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s) (PrimeDefectBounds.PointBounds2 ι
    s B)) : Prop :=
  a.withinBounds (Size2.sz k) ∧ a.Support2 (smallVertices ι s B)

private theorem origin_mem_smallVertices (B : ℕ) : (Sum.inl () : PrimeDefectBounds.PointBounds2 ι s B) ∈ smallVertices ι s B :=
    by simp [smallVertices]
private theorem gridPoint_mem_smallVertices (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : PrimeDefectBounds.PointBounds2 ι s B) ∈ smallVertices ι s B := by simp [smallVertices]

theorem unit_mem_stageSet (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    ()))) : PrimeDefectBounds.PrimeDefects ι κ φ s) ∈ PrimeDefectBounds.stageSlots κ i := by
  simp [PrimeDefectBounds.stageSlots]
theorem unit_mem_baseSet : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : PrimeDefectBounds.PrimeDefects ι κ φ s) ∈
    PrimeDefectBounds.relationSlots κ := by
  simp [PrimeDefectBounds.relationSlots]

private theorem tupleWeight_bounds (hR : 3 ≤ Size2.sz k) (x : ParameterTuple ι φ s k) (l : ι) :
    2 / (Size2.sz k : ℝ) ≤ (tupleWeight2 x l : ℝ) ∧ (tupleWeight2 x l : ℝ) ≤ 1 - 1 / (Size2.sz k : ℝ) :=
        by
  have hWitness : (x.1 l : ℕ) < Size2.sz k := (x.1 l).isLt
  have hTwoLeMax : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ Size2.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ Size2.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (tupleWeight2 x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (Size2.sz k : ℝ) := by
    rw [tupleWeight2, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hSizePos2 : (0 : ℝ) < Size2.sz k := by exact_mod_cast (show 0 < Size2.sz k by omega)
  have hTwoLeMaxReal : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hTwoLeMax
  have hMaxSuccLe : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ Size2.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hTwoLeMaxReal hSizePos2.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hSizePos2]
  exact hMaxSuccLe

private theorem tupleExpWeight_eq_weight_or_one (x : ParameterTuple ι φ s k) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) : (∃ l',
    primeDefectWeight x l = tupleWeight2 x l') ∨ primeDefectWeight x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

private theorem tupleExpWeight_bounds (hR : 3 ≤ Size2.sz k) (x : ParameterTuple ι φ s k)
    (l : PrimeDefectBounds.PrimeDefects ι κ φ s) :
    2 / (Size2.sz k : ℝ) ≤ (primeDefectWeight x l : ℝ) ∧ (primeDefectWeight x l : ℝ) ≤ 1 := by
  have hSizePos2 : (0 : ℝ) < Size2.sz k := by exact_mod_cast (show 0 < Size2.sz k by omega)
  have hThreeLeSize : (3 : ℝ) ≤ Size2.sz k := by exact_mod_cast hR
  rcases tupleExpWeight_eq_weight_or_one x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := tupleWeight_bounds hR x l'
    have hp : 0 ≤ 1 / (Size2.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hSizePos2]; linarith, le_rfl⟩

private theorem tupleExpWeight_le_one (hR : 3 ≤ Size2.sz k) (x : ParameterTuple ι φ s k)
    (l : PrimeDefectBounds.PrimeDefects ι κ φ s) : primeDefectWeight x l ≤ 1 := by
  have := (tupleExpWeight_bounds hR x l).2
  exact_mod_cast this

private theorem tupleGamma_bounds (hk : 1 ≤ k) (x : ParameterTuple ι φ s k)
    (i : Fin s) : 0 ≤ tupleGamma x i ∧ tupleGamma x i ≤ (k : ℝ) ^ 2 := by
  have hSizePos2 : (0 : ℝ) < Size2.sz k :=
      by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
  have hWitness : (x.2.1 i : ℕ) ≤ k * k * Size2.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hCoordLe : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * Size2.sz k := by
    rw [sq]; exact_mod_cast hWitness
  unfold tupleGamma
  exact ⟨by positivity, by rw [div_le_iff₀ hSizePos2]; exact hCoordLe⟩


private theorem atomCount_gridExpression (i : Fin s) :
    atomCount (gridConstraint κ n i : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
        (PrimeDefectBounds.PointBounds2 ι s
            (PrimeDefectBounds.tupleGridBound ι n s k)))) = 1 +
            (tupleGridBound ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
      (PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)))),
      (∀ b, atomCount (f b) = 1) → ((L.map f).map atomCount).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold gridConstraint
  rw [atom_count_join_expressions2, atomCount_atom, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]

private theorem stageRule_piece_spec (x : ParameterTuple ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint
    (PrimeDefectBounds.PrimeDefects ι κ
    φ s) (PrimeDefectBounds.PointBounds2 ι s
    (PrimeDefectBounds.tupleGridBound ι n s k))))
    {f : RulePiece (PrimeDefectBounds.PrimeDefects ι κ φ s) (PrimeDefectBounds.PointBounds2 ι s
        (PrimeDefectBounds.tupleGridBound ι n s k))} (hf : f ∈
        (stageRule κ n x i P).pl) :
    f.P = P ⊓ gridConstraint κ n i ⊓ PrimeDefectBounds.relationConstraint κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = PrimeDefectBounds.weightGain k s j (x.2.2.1
          i f') := by
  simp only [stageRule, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

private theorem stageRule_length_le (hφ : Fintype.card φ ≤ k) (x : ParameterTuple ι φ s k) (i : Fin s)
    (P : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s) (PrimeDefectBounds.PointBounds2 ι s
        (PrimeDefectBounds.tupleGridBound ι n s k)))) :
        (stageRule κ n x i P).pl.length ≤ k := by
  simp only [stageRule, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

private theorem atomCount_stageRuleK_le (hφ : Fintype.card φ ≤ k) (x : ParameterTuple ι φ s k) (i : Fin s)
    (P : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s) (PrimeDefectBounds.PointBounds2 ι s
        (PrimeDefectBounds.tupleGridBound ι n s k)))) :
    atomCount ((stageRule κ n x i P).K (.inl ())) ≤ 1 + k * (atomCount P + (1 +
            (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := atomCount_ruleK_le (Sum.inl ()) (stageRule κ n x i P) (atomCount P + (1 +
      (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(stageRule_piece_spec x i P hf).1, atom_count_inf, atom_count_inf, atomCount_gridExpression]; exact le_rfl)
  have hl := stageRule_length_le (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem prefixExpression_succ (x : ParameterTuple ι φ s k) (j : ℕ) : prefixExpression κ n x (j + 1) =
    if h : j < s then prefixExpression κ n x j ⊓ stageExpression κ n x ⟨j, h⟩ else prefixExpression κ n x j := rfl

private theorem prefix_atomCount_growth_bound (hφ : Fintype.card φ ≤ k) (x : ParameterTuple ι φ s k) :
    ∀ j : ℕ,
    atomCount (prefixExpression κ n x j) + (1 + (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := prefix_atomCount_growth_bound hφ x j
    rw [prefixExpression_succ]
    split_ifs with h
    · rw [atom_count_inf]
      have hK : atomCount (stageExpression κ n x ⟨j, h⟩) ≤
          1 + k * (atomCount (prefixExpression κ n x j) + (1 + (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 2) :=
        atomCount_stageRuleK_le hφ x ⟨j, h⟩ (prefixExpression κ n x j)
      calc atomCount (prefixExpression κ n x j) + atomCount (stageExpression κ n x ⟨j, h⟩) + (1 +
             (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (atomCount (prefixExpression κ n x j) + (1 +
              (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 3) := atomCount_growth_step _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 4)) :=
            Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem prefix_atomCount_eq_sum (x : ParameterTuple ι φ s k) : ∀ j : ℕ, atomCount
    (prefixExpression κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then atomCount (stageExpression κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, prefixExpression_succ]
    split_ifs with h
    · rw [atom_count_inf, prefix_atomCount_eq_sum x j]; omega
    · rw [prefix_atomCount_eq_sum x j]; omega

private theorem sum_atom_count_le_size (hL : SizeConditions ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : ParameterTuple ι φ s k) : ((List.finRange s).map fun i => atomCount
        (stageExpression κ n x i)).sum ≤ Size2.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, atomCount (stageExpression κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then atomCount (stageExpression κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then atomCount (stageExpression κ n x ⟨i,
        h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := prefix_atomCount_eq_sum (κ := κ) (n := n) x s
  have h3 := prefix_atomCount_growth_bound (κ := κ) (n := n) hφ x s
  have hB := hL.cmFieldPropertiesProof
  omega

section SizeEstimates
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Size2.sz k) (hThreeLeSize : 3 ≤ Size2.sz k)
include hk hR

private theorem baseExpression_atoms_valid : (PrimeDefectBounds.relationConstraint κ n : LatticeExpression
    (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ
    s) (PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)))).everyAtom
    (Good ι κ φ s (PrimeDefectBounds.tupleGridBound ι n s k) k) :=
  ⟨(withinBounds_t_iff _ _ _ _).2 ⟨⟨_, unit_mem_baseSet⟩, theta_nonneg2 hk,
      by nlinarith [theta_le_one (s := s) hk]⟩, origin_mem_smallVertices _⟩

private theorem gridExpression_atoms_valid (i : Fin s) :
    (gridConstraint κ n i : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
        (PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι
        n s k)))).everyAtom (Good ι κ φ s
        (PrimeDefectBounds.tupleGridBound ι n s k) k) := by
  have h0 := theta_nonneg2 (s := s) hk
  have h1 := theta_le_one (s := s) hk
  unfold gridConstraint
  refine everyAtom_supList (q := Good ι κ φ s (PrimeDefectBounds.tupleGridBound ι n s k) k) _ ?_ _ ?_
  · exact ⟨(withinBounds_t_iff _ _ _ _).2 ⟨⟨_, unit_mem_stageSet i⟩, by linarith, by nlinarith⟩, gridPoint_mem_smallVertices _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(withinBounds_t_iff _ _ _ _).2 ⟨⟨_, unit_mem_stageSet i⟩, by linarith, by nlinarith⟩, gridPoint_mem_smallVertices _ i _⟩

include hs hThreeLeSize in
private theorem stageRuleK_atoms_valid (x : ParameterTuple ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint
    (PrimeDefectBounds.PrimeDefects ι κ φ s)
    (PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))))
    (hP : P.everyAtom (Good ι κ φ s (PrimeDefectBounds.tupleGridBound ι n s k) k)) :
    ((stageRule κ n x i P).K (.inl ())).everyAtom (Good ι κ φ s (PrimeDefectBounds.tupleGridBound ι n s k) k) := by
  have h0 := theta_nonneg2 (s := s) hk
  have h1 := theta_le_one (s := s) hk
  have hg := tupleGamma_bounds hk x i
  apply everyAtom_ruleK
  · refine ⟨(withinBounds_c_iff _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩,
      supportedOn_c _ _ _⟩
    · show stageWeight2 κ x i l ≤ 1
      unfold stageWeight2
      split_ifs
      exacts [tupleExpWeight_le_one hThreeLeSize x l, zero_le_one]
    · show 1 / 2 ≤ stageWeight2 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold stageWeight2
      rw [if_pos (unit_mem_stageSet i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact ruleThreshold_nonneg hk _ hg.1
    · exact (ruleThreshold_le_quadratic hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := stageRule_piece_spec x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, gridExpression_atoms_valid hk hR i⟩, baseExpression_atoms_valid hk hR⟩
    · have hG := pieceThreshold_le_k (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(withinBounds_t_iff _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, origin_mem_smallVertices _⟩
      · show 0 ≤ f.g + PrimeDefectBounds.baseMargin k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + PrimeDefectBounds.baseMargin k s ≤ _
        rw [hgf]
        nlinarith

include hs hThreeLeSize in
private theorem prefixExpression_atoms_valid (x : ParameterTuple ι φ s k) : ∀ j : ℕ, (prefixExpression κ n x j).everyAtom
    (Good ι κ φ s (PrimeDefectBounds.tupleGridBound ι n s k) k)
  | 0 => baseExpression_atoms_valid hk hR
  | j + 1 => by
    rw [prefixExpression_succ]
    split_ifs with h
    · exact (everyAtom_inf_iff _ _ _).2 ⟨prefixExpression_atoms_valid x j, stageRuleK_atoms_valid hk hs hR hThreeLeSize x ⟨j, h⟩ _
        (prefixExpression_atoms_valid x j)⟩
    · exact prefixExpression_atoms_valid x j
end SizeEstimates

end tupleRuleSystem

end Validity

theorem discrete_rule_system_validity : discreteRuleSystemValidity := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size2.sz k := by
    have := Size2.hundred_le_lam k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ Size2.sz k := by nlinarith
  have hThreeLeSize : 3 ≤ Size2.sz k := by nlinarith
  have hSqLeSz : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Size2.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ Size2.sz k
      by omega), (show 0 < Size2.sz k
      by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (PrimeDefectBounds.PrimeDefects ι κ φ s) ≤ Size2.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < PrimeDefectBounds.defectDepth ι κ φ n s l ∧ PrimeDefectBounds.defectDepth ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((Size2.sz k : ℕ) : ℝ) ≤ (primeDefectWeight x l : ℝ) ∧ (primeDefectWeight x l : ℝ) ≤ 2 - 1 /
        ((Size2.sz k : ℕ) : ℝ)
    have h := Validity.tupleExpWeight_bounds hThreeLeSize x l
    have hSizePos2 : (1 : ℝ) ≤ Size2.sz k := by exact_mod_cast (show 1 ≤ Size2.sz k by omega)
    have : 1 / ((Size2.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hSizePos2
    exact ⟨h.1, by linarith [h.2]⟩
  · exact Validity.origin_mem_smallVertices _
  · show (((List.finRange s).map fun i => stageRule κ n x i (prefixExpression κ n x i)).map
      fun r => atomCount (r.K (Sum.inl ()))).sum ≤ Size2.sz k
    rw [List.map_map]
    exact Validity.sum_atom_count_le_size hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, Validity.stageRuleK_atoms_valid hk hs hSqLeSz hThreeLeSize x i _
      (Validity.prefixExpression_atoms_valid hk hs hSqLeSz hThreeLeSize x i),
        ?_⟩
    · show Constraint.withinBounds (Size2.sz k) (Constraint.t (Sum.inr (Sum.inl i) : PrimeDefectBounds.PointBounds2 ι s
        (PrimeDefectBounds.tupleGridBound ι n s k)) (PrimeDefectBounds.stageSlots κ i)
        (PrimeDefectBounds.baseMargin k s))
      exact (Validity.withinBounds_t_iff _ _ _ _).2 ⟨⟨_, Validity.unit_mem_stageSet i⟩, Validity.theta_nonneg2 hk,
        by nlinarith [Validity.theta_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := Validity.stageRule_piece_spec x i _ hf
      refine ⟨?_, ?_⟩
      · show PrimeDefectBounds.defectDepth ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end ArithBounds.DiscreteRules
