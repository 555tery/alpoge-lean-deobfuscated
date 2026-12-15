/- Reading edition
Combines partner dimension formulas and approximation estimates for paired atoms to bound
the error between relative lattice dimensions and normalized dimension gains of evaluated
expressions.
-/

module

public import P.CoordinateModels.V.ValuedLatticeExpressionError
public import P.CoordinateModels.A.AffineConstraintPartnerBounds
public import P.CoordinateModels.G.GeneralPositionByGradedAveraging
public import P.CoordinateModels.S.SevenSlotWittConstraintDimensions

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def AffineWeightedSystem.Pair (S : AffineWeightedSystem dep) (Z : S.Ω.Sub Unit) (b : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (coordinatesOverSlots dep T).Nonempty ∧ Z = S.translatedThresholdSub z T θ ∧ b = S.translatedWeightAnnihilator z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittPolynomials.CoordIndex dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.weightedThresholdSub ω γ ∧ b = S.lowerWeightAnnihilator ω γ
private theorem eval_map_of_sup_inf {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : LatticeExpression α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [LatticeExpression.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [LatticeExpression.eval, ih, ih', inf]

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ) (b b' : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))
private theorem partner_sup : S.partner t (b ⊔ b') = S.partner t b ⊔ S.partner t b' := by
  rw [partner, Submodule.map_sup, vectorTimesRow_sup, partner, partner]
private theorem partner_inf : S.partner t (b ⊓ b') = S.partner t b ⊓ S.partner t b' := by
  rw [partner, Submodule.map_inf _ S.h.bas.equivFun.injective, vectorTimesRow_inf, partner, partner]
private theorem dim_partner : size2 (S.partner t b) = Module.finrank (PrimeFieldClosure2 S.p) b * size2 (S.leadingCoefficientSpace t) := by
  rw [partner, dim_tensor_span, LinearEquiv.finrank_map_eq]
private theorem finrank_truncatedDual_eq_card :
    Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N) = Fintype.card (LayeredIndex S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem card_bounded_indices_pos : 0 < Fintype.card (LayeredIndex S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittPolynomials.dualIndexWeight] using S.N_pos⟩⟩
private theorem dimensionGain_bounds : 0 ≤ dimensionGain b b' ∧ dimensionGain b b' ≤ Fintype.card (LayeredIndex S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (PrimeFieldClosure2 S.p) b' : ℝ) ≤ Module.finrank (PrimeFieldClosure2 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (PrimeFieldClosure2 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (LayeredIndex S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrank_truncatedDual_eq_card)
  rw [dimensionGain]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (PrimeFieldClosure2 S.p) b')]
private theorem dimensionGain_scaled_error_le {e : ℝ} (total : |Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P| ≤ e) :
    |dimensionGain b b' * size2 (S.leadingCoefficientSpace t) -
      S.X.relativeMass S.P * (dimensionGain b b' / Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (LayeredIndex S.p dep S.P.N) := Nat.cast_pos.2 S.card_bounded_indices_pos
  obtain ⟨low, high⟩ := S.dimensionGain_bounds b b'
  have factor : dimensionGain b b' * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P * (dimensionGain b b' / Fintype.card (LayeredIndex S.p dep S.P.N)) =
      dimensionGain b b' / Fintype.card (LayeredIndex S.p dep S.P.N) *
        (Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P) := by
    field_simp
  rw [S.finrank_truncatedDual_eq_card, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end AffineWeightedSystem

theorem AffineWeightedSystem.rel_eval_partner (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ) {α : Type}
    (b : α → Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) (x y : LatticeExpression α) :
    ValuedLattice.rel (x.eval fun a => S.partner t (b a)) (y.eval fun a => S.partner t (b a)) =
      dimensionGain (x.eval b) (y.eval b) * size2 (S.leadingCoefficientSpace t) := by
  rw [eval_map_of_sup_inf (S.partner_sup t) (S.partner_inf t), eval_map_of_sup_inf (S.partner_sup t) (S.partner_inf t), ValuedLattice.rel_eq_val_sup_sub, ← S.partner_sup,
    val_eq_dim, val_eq_dim, S.dim_partner, S.dim_partner, dimensionGain, sub_mul]

private theorem UniformForSmallEpsilon.and3 {Q Q' : AffineWeightedSystem dep → ℝ → Prop} (h : UniformForSmallEpsilon dep Q) (h' : UniformForSmallEpsilon dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    UniformForSmallEpsilon dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', epsPrime, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ epsPrime, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem AffineWeightedSystem.scaled_error_mono (S : AffineWeightedSystem dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.relativeMass S.P ≤ C' * S.P.ε * S.X.relativeMass S.P := by
  gcongr
  exacts [S.relativeMass_pos.le, S.ok.ε_pos.le]

private theorem uniform_pair_bounds (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.CoordPolynomial S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ ValuedLattice.dist2 (S.blockRelationSpace t Z) (S.partner t b) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (uniform_shift_partner_dist dep C₀).and3 (uniform_weight_partner_dist dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.scaled_error_mono le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.scaled_error_mono le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.shift_constraint_bounds z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.weight_constraint_bounds ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem uniform_rel_eval_approx (dep : ι → ℕ) : UniformForSmallEpsilon dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeExpression α),
    (x.everyAtom fun a => S.Pair (Z a) (b a)) → (y.everyAtom fun a => S.Pair (Z a) (b a)) →
    |ValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.relativeMass S.P * (dimensionGain (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))| ≤ C * (atomCount x + atomCount y) * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := exists_good_degree_block_for_small_epsilon dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((uniform_pair_bounds dep C₀).and3 (uniform_slice_dim_error dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.scaled_error_mono le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.scaled_error_mono le)).and3 (total_layout_size_le dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.scaled_error_mono le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.scaled_error_mono le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.scaled_error_mono le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨stageConst, hStageConstBounds⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have hStageEstimate := abs_rel_eval_sub_le (f := S.blockRelationSpace t) (b := fun a => S.partner t (b a)) (fun Z _ => S.slice_inf t Z) (hStageConstBounds t ht)
    (hx.mono fun a => stageConst t ht _ _) (hy.mono fun a => stageConst t ht _ _)
  have hEvalErrorBound := S.dimensionGain_scaled_error_le t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.relativeMass S.P := (abs_nonneg _).trans hEvalErrorBound
  have size : (1 : ℝ) ≤ atomCount x + atomCount y := by exact_mod_cast (one_le_atomCount x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_partner] at hStageEstimate
  calc _ ≤ _ := abs_sub_le _ (dimensionGain (x.eval b) (y.eval b) * size2 (S.leadingCoefficientSpace t)) _
    _ ≤ 5 * (atomCount x + atomCount y) * (C * S.P.ε * S.X.relativeMass S.P) + (atomCount x + atomCount y) * (C * S.P.ε * S.X.relativeMass S.P) :=
      add_le_add hStageEstimate (hEvalErrorBound.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
