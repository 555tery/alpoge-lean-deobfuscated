/- Reading edition
Identifies the cardinality of bounded Witt indices and proves that one natural number
suffices for all interval dimension models with fixed parameters and tolerance.
-/

module

public import P.CoordinateModels.B.BoundedWittPolynomialTranslation
import P.CoordinateModels.G.GradingCompatibilityUnderLift

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_boundedIndex_eq_ncard (j s : B → ℕ) :
    Fintype.card (BoundedWittIndex p j s) = {I : WittPolynomials.WittMultiIndex (slotLengths j) | ∀ β,
        WittPolynomials.slotDegree p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_boundedIndex_pos (j s : B → ℕ) : 0 < Fintype.card (BoundedWittIndex p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittPolynomials.slotDegree]⟩⟩

theorem exists_uniform_interval_model_bound (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (w : IntervalDimensionModel M j c),
        Nonempty (GradedRepresentationLift w s η) := by
  obtain ⟨s, hSpec⟩ := exists_small_slotDegree_growth p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_boundedIndex_eq_ncard j s, ← card_boundedIndex_eq_ncard j fun β => s β + c * p ^ j β] at hSpec
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (BoundedWittIndex p j s) := Nat.cast_pos.2 (card_boundedIndex_pos j s)
  obtain ⟨C⟩ := exists_renaming_of_fiberCount_eq w s
  obtain ⟨Z⟩ : Nonempty (EmbeddedRealization.ScaledEmbedding C.𝕄 (Fintype.card (BoundedWittIndex p j s) : ℝ)⁻¹) :=
    EmbeddedRealization.scaled_embedding_nonempty C.𝕄 (Fintype.card (BoundedWittIndex p j s) :
        ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_boundedIndex_pos j s).ne'))
  obtain ⟨a, ha⟩ := EmbeddedRealization.exists_compatible_lift C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.lift_inf3, lift_top := Z.lift_top3
            lowerBound5 S := ?_, upperBound5 S := ?_, graded_piece_le_lift := ha.graded_piece_le_lift bound,
                lift_graded_le := ha.lift_graded_le bound, move := ha.move }⟩
  ·
    let incl : BoundedWittIndex p j s → BoundedWittIndex p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β =>
        (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.measure_le_dim_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ size2 S := ENNReal.toReal_nonneg
    refine (Z.dim_lift_le_measure_add (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 hSpec) nonneg

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
