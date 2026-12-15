/- Reading edition
Studies submodules of finitely supported sequences over ℤ/p^(m+1), covering finite
generation, cofinite membership, diagonal submodules, complements, group action
compatibility, and logarithmic relative indices with additivity formulas.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
import P.CoordinateModels.P.PrimePowerCoordinateBoxes

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates
variable {p m : ℕ}

def low (p m d : ℕ) : Condition p m := Finsupp.supported _ _ (Set.Iio d)

def IsPrimitive2 (a : LevelVector p m) : Prop := ∃ g : LinearGroup p m, PrimeCoordinates.survives g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : Condition p m} {g g' : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ}

theorem fg_iff_finite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact fg_iff_finite.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem isCofinite.not_fg (h : isCofinite N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := fg_iff_le_low.1 fg
  obtain ⟨l, mem, hundred_le_lam⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (basisVector l : LevelVector p m).support := by simpa using CoordinateBoxes.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 hundred_le_lam)

theorem isCofinite.mono (h : isCofinite N) (le : N ≤ N') : isCofinite N' := Eventually.mono h fun _ hl => le hl
theorem isCofinite.inf2 (h : isCofinite N) (h' : isCofinite N') : isCofinite (N ⊓ N') := h.and h'
theorem cofinite_top : isCofinite (⊤ : Condition p m) := .of_forall fun _ => trivial
theorem cofinite_tail (g : LinearGroup p m) (d : ℕ) : isCofinite (eventually_low_gap_top g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed hundred_le_lam
  exact Submodule.subset_span ⟨l, hundred_le_lam, fixed⟩

theorem cofinite_hyp (g : LinearGroup p m) (l : ℕ) : isCofinite (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem linePoint_fg (a : LevelVector p m) (i : ℕ) : (linearCombo a i).FG := Submodule.fg_span_singleton _
theorem diagonal_fg (g : LinearGroup p m) (j : Fin d → ℕ) : (diagonal2 g j).FG := Submodule.fg_iSup _ fun _ => linePoint_fg _ _
theorem low_fg (d : ℕ) : (low p m d).FG := fg_iff_le_low.2 ⟨d, le_rfl⟩
theorem fg_of_le (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := fg_iff_le_low.1 h
  exact fg_iff_le_low.2 ⟨d, le.trans le'⟩

theorem isTame.sup2 (h : isTame N) (h' : isTame N') : isTame (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem isTame.inf2 (h : isTame N) (h' : isTame N') : isTame (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (fg_of_le h inf_le_left)
  · exact h'.imp (fun h' => fg_of_le h' inf_le_right) h.inf2

theorem Split2.is_tame (h : Split2 g N) : isTame N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (diagonal_fg g j)
  · exact .inr ((cofinite_tail g d).mono le_sup_right)

theorem compatibleAt.is_tame {l : ℕ} (h : compatibleAt g l N) : isTame N := h.imp And.left And.left
private theorem low_eq_diagonal (d : ℕ) : low p m d = diagonal2 1 fun _ : Fin d => m + 1 := by
  rw [CoordinateBoxes.full_diagonal_eq_initial_span, low, Finsupp.supported_eq_span_single]
  rfl

private theorem isCompl_diagonal_tail_aux (g : LinearGroup p m) (d : ℕ) : IsCompl (diagonal2 g fun _ : Fin d =>
    m + 1) (eventually_low_gap_top g d) := by
  simpa only [CoordinateBoxes.full_diagonal_eq_initial_span, eventually_low_gap_top,
      Set.compl_Iio] using CoordinateBoxes.is_compl_basis_spans g (Set.Iio d)

private theorem isCompl_low_tail_aux (d : ℕ) : IsCompl (low p m d) (eventually_low_gap_top 1 d) :=
    low_eq_diagonal (p := p) (m := m) d ▸ isCompl_diagonal_tail_aux 1 d

theorem eq_low_sup_tail (h : ∀ l, d ≤ l → basisVector l ∈ C) : C = C ⊓ low p m d ⊔ eventually_low_gap_top 1 d := by
  have le : eventually_low_gap_top 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (isCompl_low_tail_aux d).sup_eq_top, inf_top_eq]

theorem isCompl_low_tail (d : ℕ) : IsCompl (low p m d) (eventually_low_gap_top 1 d) :=
  isCompl_low_tail_aux d

theorem isCompl_span_hyp (g : LinearGroup p m) (l : ℕ) : IsCompl (.span _ {PrimeCoordinates.survives g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using CoordinateBoxes.is_compl_basis_spans g {l}

theorem isCompl_diagonal_tail (g : LinearGroup p m) (d : ℕ) : IsCompl (diagonal2 g fun _ : Fin d => m + 1) (eventually_low_gap_top g d) :=
  isCompl_diagonal_tail_aux g d

theorem actOn_one (N : Condition p m) : modularAction 1 N = N :=
  Submodule.map_id N

theorem actOn_mul (g g' : LinearGroup p m) (N : Condition p m) : modularAction (g * g') N = modularAction g (modularAction g' N) :=
  Submodule.map_comp _ _ N

theorem act_sup : modularAction g (N ⊔ N') = modularAction g N ⊔ modularAction g N' := Submodule.map_sup _ _ _
theorem act_inf : modularAction g (N ⊓ N') = modularAction g N ⊓ modularAction g N' := Submodule.map_inf _ g.1.injective
theorem act_bot : modularAction g (⊥ : Condition p m) = ⊥ := Submodule.map_bot _

theorem act_span (s : Set (LevelVector p m)) : modularAction g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem act_linePoint (a : LevelVector p m) (i : ℕ) : modularAction g (linearCombo a i) = linearCombo (g.1 a) i := by
  rw [linearCombo, act_span, Set.image_singleton, map_smul, linearCombo]

theorem act_diagonal : modularAction g (diagonal2 g' j) = diagonal2 (g * g') j := by
  rw [diagonal2, modularAction, Submodule.map_iSup]
  exact iSup_congr fun l => act_linePoint _ _

theorem act_hyp (l : ℕ) : modularAction g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, act_span, ← Set.image_comp]
  rfl

theorem act_fg_iff : (modularAction g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← actOn_one N, ← inv_mul_cancel g, actOn_mul]
  exact h.map _

theorem act_cofinite_iff : isCofinite (modularAction g N) ↔ isCofinite N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = basisVector l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem isTame.modularAction (h : isTame N) (g : LinearGroup p m) : isTame (modularAction g N) := h.imp act_fg_iff.2 act_cofinite_iff.2

theorem compatibleAt.modularAction {l : ℕ} (h : compatibleAt g' l N) (g : LinearGroup p m) : compatibleAt (g *
    g') l (modularAction g N) := by
  refine h.imp (fun h => ⟨act_fg_iff.2 h.1, ?_⟩) fun h => ⟨act_cofinite_iff.2 h.1, _, h.2, rfl⟩
  rw [← act_hyp]
  exact Submodule.map_mono h.2

private theorem act_low_le (h : finitaryLinearGroup.Support2 g d) : modularAction g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, act_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem eventually_act_low (g : LinearGroup p m) : ∀ᶠ d in atTop,
    modularAction g (low p m d) = low p m d ∧ eventually_low_gap_top g d = eventually_low_gap_top 1 d ∧
        (diagonal2 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, finitaryLinearGroup.eventually_supportedOn g⁻¹] with d h h'
  have hLowFixed : modularAction g (low p m d) = low p m d := by
    refine le_antisymm (act_low_le h) ?_
    conv_lhs => rw [← actOn_one (low p m d), ← mul_inv_cancel g, actOn_mul]
    exact Submodule.map_mono (act_low_le h')
  refine ⟨hLowFixed, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← hLowFixed, low_eq_diagonal, act_diagonal, mul_one]

theorem linePoint_full (a : LevelVector p m) : linearCombo a (m + 1) = .span _ {a} := by simp [linearCombo]
theorem linePoint_zero (a : LevelVector p m) : linearCombo a 0 = ⊥ := by
  rw [linearCombo, CoordinateBoxes.prime_pow_eq_zero_of_le_exponent (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem linePoint_mono (a : LevelVector p m) {i i' : ℕ} (h : i ≤ i') : linearCombo a i ≤ linearCombo a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [linearCombo, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem reduce_basis_ne_zero (g : LinearGroup p m) (l : ℕ) : reduceCoeffs (PrimeCoordinates.survives g l) ≠ 0 := fun zero => by
  have hPowSmulSurvivesZero : (p : ZMod (p ^ (m + 1))) ^ m • PrimeCoordinates.survives g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := CoordinateBoxes.zeroth_digit_eq_zero_iff_dvd.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hPowSmulSurvivesZero
  exact CoordinateBoxes.prime_pow_ne_zero_of_le le_rfl hPowSmulSurvivesZero

theorem isPrimitive_iff {a : LevelVector p m} : IsPrimitive2 a ↔ reduceCoeffs a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ reduce_basis_ne_zero g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_partition_chain_coordinates (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem basis_isPrimitive (g : LinearGroup p m) (l : ℕ) : IsPrimitive2 (PrimeCoordinates.survives g l) :=
  isPrimitive_iff.2 (reduce_basis_ne_zero g l)

set_option linter.unusedVariables false in
theorem mem_diagonal_iff (hj : ∀ l, j l ≤ m + 1) {a : LevelVector p m} : a ∈ diagonal2 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.mem_box_iff_dvd]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), CoordinateBoxes.modulus_pow_dvd_iff_zero] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, CoordinateBoxes.modulus_pow_dvd_iff_zero] using h.2 l (not_lt.1 hl)

theorem linePoint_le_diagonal_iff (hj : ∀ l, j l ≤ m + 1) {a : LevelVector p m} {i : ℕ} (hi : i ≤ m + 1) :
    linearCombo a i ≤ diagonal2 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [linearCombo, Submodule.span_singleton_le_iff_mem, mem_diagonal_iff hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [CoordinateBoxes.prime_pow_dvd_pow_mul_iff (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← CoordinateBoxes.modulus_pow_dvd_iff_zero, CoordinateBoxes.prime_pow_dvd_pow_mul_iff le_rfl, Nat.sub_sub_self hi]

theorem diagonal_pad_zero {d' : ℕ} (h : d ≤ d') :
    diagonal2 g j = diagonal2 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.diagonal_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem diagonal_tail_pad {d' : ℕ} (h : d ≤ d') : diagonal2 g j ⊔ eventually_low_gap_top g d =
    (diagonal2 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ eventually_low_gap_top g d' := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.tail_span_eq_box,
      CoordinateBoxes.tail_span_eq_box, CoordinateBoxes.box_sup_box, CoordinateBoxes.box_sup_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem diagonal_tail_inf (hj : ∀ l, j l ≤ m + 1) :
    (diagonal2 g j ⊔ eventually_low_gap_top g d) ⊓ (diagonal2 g fun _ : Fin d => m + 1) = diagonal2 g j := by
  have le : diagonal2 g j ≤ diagonal2 g fun _ : Fin d => m + 1 := iSup_mono fun l => linePoint_mono _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (isCompl_diagonal_tail_aux g d).symm.inf_eq_bot, sup_bot_eq]

private theorem diagonal_succ (j : Fin (d + 1) → ℕ) :
    diagonal2 g j = (diagonal2 g fun l : Fin d => j l.castSucc) ⊔ linearCombo (PrimeCoordinates.survives g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => linearCombo (PrimeCoordinates.survives g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => linearCombo (PrimeCoordinates.survives g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => linearCombo (PrimeCoordinates.survives g l) (j l)) (Fin.last d)

private theorem diagonal_pair (i i' : ℕ) : diagonal2 g ![i, i'] = linearCombo (PrimeCoordinates.survives g 0) i ⊔
    linearCombo (PrimeCoordinates.survives g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem exists_shear_diagonal (g : LinearGroup p m) (s) : ∃ g' : LinearGroup p m, PrimeCoordinates.survives g' 0 =
    PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1 ∧
    (∀ l, l ≠ 0 → PrimeCoordinates.survives g' l = PrimeCoordinates.survives g l) ∧ skewLattice g s = diagonal2 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := CoordinateBoxes.exists_move_weighted_copies (p := p) (m := m) s
  have zero' : PrimeCoordinates.survives (g * t) 0 = PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have hSurvivesEqOffZero : ∀ l, l ≠ 0 → PrimeCoordinates.survives (g * t) l = PrimeCoordinates.survives g l :=
      fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', hSurvivesEqOffZero, ?_⟩
  rw [diagonal_pair, linePoint_full, zero', hSurvivesEqOffZero 1 one_ne_zero, linearCombo, Nat.add_sub_cancel_left,
      pow_one, skewLattice, Submodule.span_insert]

theorem span_two_eq_diagonal (g : LinearGroup p m) : (.span _ {PrimeCoordinates.survives g 0,
    PrimeCoordinates.survives g 1} : Condition p m) = diagonal2 g ![m + 1, m + 1] := by
  rw [diagonal_pair, linePoint_full, linePoint_full, Submodule.span_insert]

theorem relIndex_ne_zero2 (h : A.FG ∨ isCofinite N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : Condition p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := fg_iff_finite.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : eventually_low_gap_top 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((isCompl_low_tail_aux d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (low_fg d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem logIndex_eq_zero_of_le (h : A ≤ N) : logRelIndex A N = 0 := by
  rw [logRelIndex, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem logIndex_inf (A N : Condition p m) : logRelIndex A (A ⊓ N) = logRelIndex A N := by
  rw [logRelIndex, logRelIndex, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem logIndex_sup (A N : Condition p m) : logRelIndex (A ⊔ N) N = logRelIndex A N := by
  rw [logRelIndex, logRelIndex, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem logIndex_tower {N'' : Condition p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ isCofinite N'') :
    logRelIndex N N'' = logRelIndex N N' + logRelIndex N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := relIndex_ne_zero2 h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [logRelIndex, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem logIndex_sup_inf (h : N.FG) (h' : N'.FG) : logRelIndex (N ⊔ N') ⊥ + logRelIndex (N ⊓ N') ⊥ =
    logRelIndex N ⊥ + logRelIndex N' ⊥ := by
  rw [logIndex_tower bot_le le_sup_right (.inl (h.sup h')), logIndex_tower (N := N) bot_le inf_le_left (.inl h), logIndex_sup,
    logIndex_inf]
  ring

private theorem logIndex_basis_line (g : LinearGroup p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    logRelIndex (linearCombo (PrimeCoordinates.survives g l) i) ⊥ = i := by
  have hSpan3 : ∀ x : LevelVector p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (PrimeCoordinates.survives g l)) := fun c c' e => by
    have : g.1 (c • basisVector l) = g.1 (c' • basisVector l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (PrimeCoordinates.survives g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [CoordinateBoxes.add_order_complementary_prime_pow hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [logRelIndex, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, linearCombo, hSpan3, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem logIndex_diagonal (hj : ∀ l, j l ≤ m + 1) : logRelIndex (diagonal2 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [logIndex_eq_zero_of_le (A := diagonal2 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (diagonal2 g fun l : Fin d => j l.castSucc) ≤ diagonal2 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => linePoint_mono _ (hj _)
    have high : linearCombo (PrimeCoordinates.survives g d) (j (Fin.last d)) ≤ eventually_low_gap_top g d :=
      ((linePoint_mono _ (hj _)).trans (linePoint_full _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have hSurvivesLastAux := logIndex_sup_inf (diagonal_fg g fun l : Fin d => j l.castSucc) (linePoint_fg
        (PrimeCoordinates.survives g d) (j (Fin.last d)))
    rw [((isCompl_diagonal_tail_aux g d).disjoint.mono low high).eq_bot, logIndex_eq_zero_of_le le_rfl, add_zero, ← diagonal_succ,
      ih fun l => hj _, logIndex_basis_line g d (hj _)] at hSurvivesLastAux
    rw [hSurvivesLastAux, Fin.sum_univ_castSucc]

theorem logIndex_primitive_line {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) :
    logRelIndex (linearCombo a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact logIndex_basis_line g 0 hi

theorem logIndex_isCompl (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logRelIndex N A' = logRelIndex (N ⊓ A) ⊥ ∧ logRelIndex ⊤ (N ⊔ A') = logRelIndex A N := by
  constructor
  · have hInfEqBot : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← logIndex_inf N A']
    conv_lhs => enter [1]; rw [hN]
    rw [logIndex_sup, ← logIndex_inf, hInfEqBot]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, logIndex_sup, ← logIndex_inf, meet, logIndex_inf]

end AuxiliaryTheory.CoordinateModels
