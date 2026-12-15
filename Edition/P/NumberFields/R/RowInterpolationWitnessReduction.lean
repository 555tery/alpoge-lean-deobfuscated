/- Reading edition
Derives a Gram lower bound from projective local pairings and degree, and relates
simultaneous row additions to individual shears on supported rows.
-/

import P.NumberFields.R.RowInterpolationReductionStatements
import P.NumberFields.F.FrameShearsAndModelPointGeometry

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace RowGramBoundOfExactInputs

variable {p : ℕ} [Fact p.Prime]

theorem residue_point_injective {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => residueProjectivePoint (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem residue_interp_dist_le_sum {W : PrimeCoordinates.ResidueClosureModel p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) :
    dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u s) (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := residue_point_injective hN
  refine (PrimeCoordinates.dist_supportFiberLimit_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem norm_eq2 [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → SampleDomain → ZMod (p ^ n)) {w w' : Matrix σ A (ResidueClosureWittVectors p)} (a : σ × Fin n → ℝ≥0)
    (hDataZ : Uniform2 (fun ω α => Z α ω))
    (hw : IsFrame2 w) (hw' : IsFrame2 w') : norm2 (ξ Z w a) = norm2 (ξ Z w' a) := by
  have h := hR.gram Z w a a hDataZ hw
  have h' := hR.gram Z w' a a hDataZ hw'
  rw [MetricCone2.inner_self] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (MetricCone2.normOf_nonneg _) (MetricCone2.normOf_nonneg _) two_ne_zero).1 h

end RowGramBoundOfExactInputs

open RowGramBoundOfExactInputs in
theorem row_gram_bound_of_exact_inputs : RowGramBoundOfExactInputs := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hDataZ hw hinj hI hN hs
  set z : ResidueClosureWittVectors p → W.M.F := fun t => ξ Z (inverseBasisMatrix top bot t w) a
  set X := norm2 (ξ Z w a)
  have hX : 0 ≤ X := MetricCone2.normOf_nonneg _
  have hzs : norm2 (z s) = X :=
    norm_eq2 hR Z a hDataZ (SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows hinj s hw) hw
  have hex := hE Z w a top bot k N s hDataZ hw hinj hI hN hs
  have hd := residue_interp_dist_le_sum hN u (fun v => z (N v : ResidueClosureWittVectors p)) (wittResiduePoint s)
  have hip := inner_sub_le_norm_mul_dist (z s) (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) (fun v => z (N v : ResidueClosureWittVectors p))
      (wittResiduePoint s))
    (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s))
  rw [inner_comm (z s), inner_comm (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : ResidueClosureWittVectors p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : ResidueClosureWittVectors p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : ResidueClosureWittVectors p))) - pairedMassDifference κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold pairedMassDifference at hex ⊢
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace ExactRowBoundOfWitness

theorem gram_self_eq_norm_sq_of_frame {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}
    {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ} (hR : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → SampleDomain → ZMod (p ^ n)} (hDataZ : Uniform2 (fun ω α => Z α ω))
    {w w' : Matrix σ A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (hw' : IsFrame2 w') (a : σ × Fin n → ℝ≥0) :
    pairing2 (ξ Z w' a) (ξ Z w' a) = norm2 (ξ Z w a) ^ 2 := by
  rw [← inner_self, hR.gram Z w' a a hDataZ hw', hR.gram Z w a a hDataZ hw]

theorem sum_pairings_sub_degree_le_gram {p : ℕ} [Fact p.Prime] (W : PrimeCoordinates.ResidueClosureModel p) {k : ℕ}
    {N : Fin k → OnePoint (PrimeCoordinates.PrimeFieldClosure p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M) (hc : c.HasFiniteDegree2)
    (s : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) :
    ∑ v, c.localPairing (N v) (u v) - c.degree4 ≤ pairing2 (perfectFieldFiltration p N u s) (c.eval2 s) := by
  classical
  have hle := (PrimeCoordinates.projective_limit_condition p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [LocalModels.ProjectiveFiltration.filtrationScore, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hGradedEq := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber c (PrimeCoordinates.projectiveLimit p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [PrimeCoordinates.generic_fiber_projective_limit] at hGradedEq
  unfold perfectFieldFiltration
  rw [inner_comm]
  linarith

end ExactRowBoundOfWitness

open ExactRowBoundOfWitness in
theorem exact_row_bound_of_witness : ExactRowBoundOfWitness := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hDataZ hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hDataZ hw hinj hI hN hs
  have hK : Function.Injective (fun v => residueProjectivePoint (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_pairings_sub_degree_le_gram W hK (fun v => ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) c hc.fin
      (wittResiduePoint s)
  rw [hc.fib] at key
  have hDeg := hc.deg
  simp only [gram_self_eq_norm_sq_of_frame hR hDataZ hw (SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hDeg
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace RowPairSupportReduction

theorem injective_unit_pair_of_ne {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section PointDifferenceCriterion

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_top_eq {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNonzero
    have h : top β' ≠ top β := fun h => hNonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem add_scaled_rows_eq_shear_on_pair (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    inverseBasisMatrix top bot t w α = rowShear (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [inverseBasisMatrix, rowShear, sum_ite_top_eq hinj β]
    simp
  · simp [inverseBasisMatrix, rowShear, hsep]

theorem shear_sub_after_add_scaled_rows (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    rowShear (top β) (bot β) (t' - u) (inverseBasisMatrix top bot u w) α =
        rowShear (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [inverseBasisMatrix, rowShear, sum_ite_top_eq hinj β]
    simp [hsep]
    ring
  · simp [inverseBasisMatrix, rowShear, hsep]

end PointDifferenceCriterion

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {ξ : WittFrameCombination W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → SampleDomain → ZMod (p ^ n)}

theorem combination_eq_of_agree_on_support (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) (hM' : IsFrame2 M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hDataZ hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a hDataZ hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end RowPairSupportReduction

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end
