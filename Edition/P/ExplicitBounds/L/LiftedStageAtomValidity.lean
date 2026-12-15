/- Reading edition
Verifies the coefficient, offset and vertex conditions for scale atoms and derives
preliminary validity and vertex restrictions for both kinds of lifted expressions.
-/

import P.ExplicitBounds.L.LatticeRealizationCertificates

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open scoped NNReal

variable {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ}

private theorem one_le_m (h : StandingAssumptions T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.valid2.card.2.2.trans_le h.k_le_m)

private theorem abs_le_twice_cube (h : StandingAssumptions T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := one_le_m h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem one_le_m_cube (h : StandingAssumptions T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (one_le_m h)

private theorem exists_digit_of_slot (h : T.WellFormed) (l : T.ι) : ∃ β : G.SignedDigitExpansion T.dep,
    G.SignedDigitExpansion.slot β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem digit_subset_card_le_k_sq (h : T.WellFormed) (U : Finset T.ι) : G.o097893 T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.SignedDigitExpansion T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem prelimValid_of_y_zero (h : StandingAssumptions T s m) {a : StageAtom T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (hExistsHalfLe : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (hAbsBetaLe : |a.β| ≤ 2 * (m : ℝ) ^ 3) : StageAtom.IsBounded2 T m a :=
  ⟨hle, hExistsHalfLe, hAbsBetaLe, fun _ => hy ▸ h.valid2.zero⟩

private theorem single_one_apply_le_one (β β' : G.SignedDigitExpansion T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.SignedDigitExpansion T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNonzero <;> simp [*]

private theorem volume_atom_valid (h : StandingAssumptions T s m) (β : G.SignedDigitExpansion T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    StageAtom.IsBounded2 T m (G.InfiniteDepthScaling.volume3 T.dep β α) ∧ StageAtom.GenericFiberDistBound T
        (G.InfiniteDepthScaling.volume3 T.dep β α) :=
  ⟨prelimValid_of_y_zero h rfl (fun β' => ⟨single_one_apply_le_one β β', single_one_apply_le_one β β'⟩)
    ⟨β, .inl (by simp [G.InfiniteDepthScaling.volume3])⟩ hα, rfl, le_rfl⟩

private theorem single_t_atom_valid (h : StandingAssumptions T s m) (β : G.SignedDigitExpansion T.dep) :
    StageAtom.IsBounded2 T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      StageAtom.GenericFiberDistBound T (⟨0, 0, Pi.single β 1, 0⟩ : StageAtom T) :=
  ⟨prelimValid_of_y_zero h rfl (fun β' => ⟨zero_le_one, single_one_apply_le_one β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem weighted_cut_atom_valid (h : StandingAssumptions T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (hExistsHalfLe : ∃ l, 1 / 2 ≤ ω l) (hGammaNonneg2 : 0 ≤ γ) (hγ : γ ≤ m) :
    StageAtom.IsBounded2 T m (G.InfiniteDepthScaling.cut2 T.dep s ω γ) ∧
      StageAtom.GenericFiberDistBound T (G.InfiniteDepthScaling.cut2 T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := hExistsHalfLe
  obtain ⟨β, rfl⟩ := exists_digit_of_slot h.valid2 l
  refine ⟨prelimValid_of_y_zero h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right hGammaNonneg2 h.N_le
  have := one_le_m_cube h
  exact abs_le_twice_cube h (x := γ * s.N) (by nlinarith [s.N_pos]) (by linarith)

private theorem t_constraint_atom_prelimValid (h : StandingAssumptions T s m) {y : TaggedVertex T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    StageAtom.IsBounded2 T m (G.InfiniteDepthScaling.controlled_approx_of_same_point T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := exists_digit_of_slot h.valid2 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.InfiniteDepthScaling.controlled_approx_of_same_point]
    split_ifs <;> simp
  · simp [G.InfiniteDepthScaling.controlled_approx_of_same_point, hl]
  have hnb : (G.o097893 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (digit_subset_card_le_k_sq h.valid2 U).trans (Nat.pow_le_pow_left h.k_le_m 2)
  have hA : (G.o097893 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.A_le_m s.A_pos.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.N_le
  have := mul_nonneg (Nat.cast_nonneg (G.o097893 T.dep U)) s.A_pos.le
  have := mul_nonneg hθ₀ s.N_pos.le
  exact abs_le_twice_cube h (by simp only [G.InfiniteDepthScaling.controlled_approx_of_same_point]; linarith)
    (by simp only [G.InfiniteDepthScaling.controlled_approx_of_same_point]; nlinarith)

private theorem everyAtom_M_valid (h : StandingAssumptions T s m) :
    (G.InfiniteDepthScaling.M T.dep s : LatticeExpression (StageAtom T)).everyAtom
      (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) := by
  have := one_le_m_cube h
  have hβ (β : G.SignedDigitExpansion T.dep) : (G.InfiniteDepthScaling.slotCell T.dep s β : LatticeExpression (StageAtom T)).everyAtom
      (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) :=
    ⟨volume_atom_valid h β (abs_le_twice_cube h (by linarith [s.A_pos])
      (by linarith [h.A_le_m])), single_t_atom_valid h β⟩
  obtain ⟨l⟩ := h.valid2.ne
  obtain ⟨β₀, -⟩ := exists_digit_of_slot h.valid2 l
  unfold G.InfiniteDepthScaling.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (LatticeExpression.everyAtom_infList ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem everyAtom_wittPolynomial_valid (h : StandingAssumptions T s m) :
    (G.InfiniteDepthScaling.CoordPolynomial T.dep s : LatticeExpression (StageAtom T)).everyAtom
      (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) := by
  have hm := one_le_m h
  obtain ⟨l⟩ := h.valid2.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.epsilon_le_one3, h.N_le, s.ε_pos, s.N_pos]
  have := one_le_m_cube h
  refine ⟨everyAtom_M_valid h, (LatticeExpression.everyAtom_supList ..).2 ⟨weighted_cut_atom_valid h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => volume_atom_valid h β ?_⟩⟩
  exact abs_le_twice_cube h (by nlinarith [s.A_pos, s.ε_pos, s.N_pos])
    (by linarith [h.A_le_m])

theorem scale_base_atoms_valid (h : StandingAssumptions T s m) :
    (G.InfiniteDepthScaling.M T.dep s : LatticeExpression (StageAtom T)).everyAtom
        (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) ∧
      (G.InfiniteDepthScaling.CoordPolynomial T.dep s : LatticeExpression (StageAtom T)).everyAtom
        (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) :=
  ⟨everyAtom_M_valid h, everyAtom_wittPolynomial_valid h⟩

theorem false_lift_atoms_valid : untaggedAtomsAdmissible := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k_le_m
  have hfix (a : StageAtom T) (ha : StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) :
      StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (everyAtom_M_valid h).mono hfix
  have hO := (everyAtom_wittPolynomial_valid h).mono hfix
  refine LatticeExpression.everyAtom.compose_sum (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, t_constraint_atom_prelimValid h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, hExistsHalfLe, hGammaNonneg2, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (weighted_cut_atom_valid h hω hExistsHalfLe hGammaNonneg2 (hγ.trans hk))⟩, hO⟩

theorem true_lift_t_atoms_valid : taggedAtomAdmissible := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : StageAtom T) (ha : StageAtom.IsBounded2 T m a ∧ StageAtom.GenericFiberDistBound T a) :
      StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(everyAtom_M_valid h).mono hfix, t_constraint_atom_prelimValid h hU hθ₀ (hθ.trans (by exact_mod_cast h.k_le_m))
    nofun, .inl rfl⟩, (everyAtom_wittPolynomial_valid h).mono hfix⟩

end ArithBounds.LatticeRealization
