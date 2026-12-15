/- Reading edition
Extends prime frame approximation bounds from individual atoms to lattice expressions and
bounds the distance between two elements approximating the same family.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount one_le_atomCount)

namespace LocalGeodesicModel
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : LocalGeodesicModel K dep τ}

theorem tower_mono_base (ops : reductionApproximationLatticeLaws) (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) {T : A.M.Sub Unit} {U : LocalSubmoduleFamily A n (IsPlaneNorm dep)}
    {ϱ secondWeight : ℝ} {c c' : ℕ} (h : a.HasLocalSubmoduleApproximation T U ϱ c) (hGammaLe10 : ϱ ≤ secondWeight) (hc : c ≤ c') : a.HasLocalSubmoduleApproximation T U secondWeight c' :=
  (ops a hN hS T T U U ϱ secondWeight c c' h).1 hGammaLe10 hc

theorem approximation_eval_of_every_atom (ops : reductionApproximationLatticeLaws) (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → LocalSubmoduleFamily A n (IsPlaneNorm dep)) (ϱ : ℝ) (c : ℕ) (x : LatticeExpression α) (hx : x.everyAtom fun i => a.HasLocalSubmoduleApproximation (f i) (U i) ϱ c)
    (hc : atomCount x * (c + 1) ≤ K.Q ^ 9) :
    a.HasLocalSubmoduleApproximation (x.eval f) (fun P E => x.eval fun i => U i P E)
      (atomCount x * ϱ + ((atomCount x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (atomCount x * (c + 1) - 1) := by
  induction x with
  | atom i => exact tower_mono_base ops hN hS hx (by simp [atomCount]) (by simp [atomCount])
  | sup x y ihx ihy =>
    have hw : atomCount (LatticeExpression.sup x y) = atomCount x + atomCount y := rfl
    have hpx : 0 < atomCount x * (c + 1) := Nat.mul_pos (one_le_atomCount x) c.succ_pos
    have hpy : 0 < atomCount y * (c + 1) := Nat.mul_pos (one_le_atomCount y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine tower_mono_base ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : atomCount (LatticeExpression.inf x y) = atomCount x + atomCount y := rfl
    have hpx : 0 < atomCount x * (c + 1) := Nat.mul_pos (one_le_atomCount x) c.succ_pos
    have hpy : 0 < atomCount y * (c + 1) := Nat.mul_pos (one_le_atomCount y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine tower_mono_base ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem dist_le_of_common_approximation2 (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (hR : layeredChainIndexLaws) (hF : gradedFamilyOfGeodesicProfile) (ops : reductionApproximationLatticeLaws) (hN : K.Admissible6)
    (hS : RectangleRepresentation K dep τ) {T T' : A.M.Sub Unit} {U : LocalSubmoduleFamily A n (IsPlaneNorm dep)} {ϱ secondWeight : ℝ} {c c' : ℕ}
    (hT : a.HasLocalSubmoduleApproximation T U ϱ c) (hT' : a.HasLocalSubmoduleApproximation T' U secondWeight c') (hcc : c + c' ≤ K.Q ^ 9) :
    ValuedLattice.dist2 T T' ≤ 2 * (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ secondWeight c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, hB3Size, h₃⟩ :=
    (hF K hN a.F a.F a.finiteBlockFiltration 1 a.hCoordFamily (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := infinite_depth_scaling_laws.var
  have hμ : 0 ≤ K.μ := hN.levelBounds3.1.trans hN.levelBounds3.2.1
  have hConstLe : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have hIndexIneq := hN.hundred_mul_q_pow_le_of_lt (i := 9) (j := 60) (by norm_num)
    have h1 := hN.one_le_q_pow 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPMem, hPNotMem⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra hNonzero
    push_neg at hNonzero
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => hNonzero P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right hConstLe hμ
    linarith [hN.width_params_exist]
  have hP₁ := h₁ P hPMem fun h => hPNotMem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P hPMem fun h => hPNotMem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P hPMem fun h => hPNotMem (Finset.mem_union_right _ h)
  have hMono := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.piBound2.1])
  have hd₁ := hP₁.2 E hMono
  have hd₂ := hP₂.2 E hMono
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := ValuedLattice.abs_val_sub_le_valDist (A.red P (T ⊔ T')) (U P E)
  have v₂ := ValuedLattice.abs_val_sub_le_valDist (A.red P (T ⊓ T')) (U P E)
  have r₁ : ValuedLattice.val (A.red P (T ⊔ T')) = ValuedLattice.val (T ⊔ T') := A.dim_red P _
  have r₂ : ValuedLattice.val (A.red P (T ⊓ T')) = ValuedLattice.val (T ⊓ T') := A.dim_red P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show ValuedLattice.val (T ⊔ T') - ValuedLattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end LocalGeodesicModel

theorem frame_approximation_properties : DistanceCaseReduction := by
  intro infinite_depth_scaling_laws hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ secondWeight c c' hT hT' hcc =>
    LocalGeodesicModel.dist_le_of_common_approximation2 infinite_depth_scaling_laws hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine LocalGeodesicModel.tower_mono_base ops hN hS (LocalGeodesicModel.approximation_eval_of_every_atom ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ atomCount x := by exact_mod_cast one_le_atomCount x
  nlinarith

end ArithmeticCore.E.InfiniteDepthScaling
