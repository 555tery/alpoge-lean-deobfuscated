/- Reading edition
Proves that local submodule approximations are monotone in parameters and stable under
lattice expressions with error growing with atom count. Bounds the distance between two
approximated submodules.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (ModApprox)
open ArithmeticCore.G (IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount one_le_atomCount)

namespace LocalApproximationLatticeLaws
variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : LocalGeodesicModel K dep τ}

theorem tower_mono_base (ops : reductionApproximationLatticeLaws) (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) {T : A.M.Sub Unit}
    {U : LocalSubmoduleFamily K dep} {ϱ secondWeight : ℝ} {c c' : ℕ} (h : a.HasLocalSubmoduleApproximation T U ϱ c) (hGammaLe10 : ϱ ≤ secondWeight) (hc : c ≤ c') :
    a.HasLocalSubmoduleApproximation T U secondWeight c' :=
  (ops a hN hS T T U U ϱ secondWeight c c' h).1 hGammaLe10 hc

theorem approximation_eval_lattice_expr (ops : reductionApproximationLatticeLaws) (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → LocalSubmoduleFamily K dep) (ϱ : ℝ) (c : ℕ) (x : LatticeExpression α)
    (hx : x.everyAtom fun i => a.HasLocalSubmoduleApproximation (f i) (U i) ϱ c) (hc : atomCount x * (c + 1) ≤ K.Q ^ 9) :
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
    refine tower_mono_base ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : atomCount (LatticeExpression.inf x y) = atomCount x + atomCount y := rfl
    have hpx : 0 < atomCount x * (c + 1) := Nat.mul_pos (one_le_atomCount x) c.succ_pos
    have hpy : 0 < atomCount y * (c + 1) := Nat.mul_pos (one_le_atomCount y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine tower_mono_base ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem dist_le_of_two_approximations (primeDensityFilter : ForMostGoodPrimesLawsHold) (hR : layeredChainIndexLaws) (box : ProfileRenaming) (ops : reductionApproximationLatticeLaws)
    (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) {T T' : A.M.Sub Unit} {U : LocalSubmoduleFamily K dep} {ϱ secondWeight : ℝ}
    {c c' : ℕ} (hT : a.HasLocalSubmoduleApproximation T U ϱ c) (hT' : a.HasLocalSubmoduleApproximation T' U secondWeight c') (hcc : c + c' ≤ K.Q ^ 9) :
    ValuedLattice.dist2 T T' ≤ 2 * (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ secondWeight c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hBoxBound : K.S.StructuralData a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.finiteBlockFiltration a.hCoordFamily (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.levelBounds3.1).trans hN.levelBounds3.2.1
  have hConstLe : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have hPowLe : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.Q_lower_bound; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.Q_lower_bound; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPSpec, hP₁, hP₂⟩ := (primeDensityFilter K.S).exists_of_lt_card ((primeDensityFilter K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hConstLe hμ
    push_cast at hm ⊢
    linarith [hN.width_params_exist])
  obtain ⟨E, hE⟩ := hBoxBound P hPSpec
  have hDivisible : ModApprox ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hDivisible
  have hd₂ := hP₂ E hDivisible
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := ValuedLattice.abs_val_sub_le_valDist (A.reduce2 P (T ⊔ T')) (U P E)
  have v₂ := ValuedLattice.abs_val_sub_le_valDist (A.reduce2 P (T ⊓ T')) (U P E)
  have r₁ : ValuedLattice.val (A.reduce2 P (T ⊔ T')) = ValuedLattice.val (T ⊔ T') := A.dim_red P _
  have r₂ : ValuedLattice.val (A.reduce2 P (T ⊓ T')) = ValuedLattice.val (T ⊓ T') := A.dim_red P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change ValuedLattice.val (T ⊔ T') - ValuedLattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end LocalApproximationLatticeLaws

theorem local_approximation_lattice_laws : evaluationInputReduction := by
  intro primeDensityFilter hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ secondWeight c c' hT hT' hcc =>
    LocalApproximationLatticeLaws.dist_le_of_two_approximations primeDensityFilter hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine LocalApproximationLatticeLaws.tower_mono_base ops hN hS (LocalApproximationLatticeLaws.approximation_eval_lattice_expr ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ atomCount x := by exact_mod_cast one_le_atomCount x
  nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
