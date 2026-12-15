/- Reading edition
Proves invariance under paired row additions with equal weights, computes adjacent-level
Gram identities, and derives a distance bound of √(2κ) from pairing estimates.
-/

import P.NumberFields.R.RowInterpolationReductionStatements
import P.NumberFields.R.RowInterpolationWitnessAdditivity
import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace SaturationOfEqualPairedWeights

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_addScaledRows {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : ResidueClosureWittVectors p) {M : Matrix σ A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) :
    IsFrame2 (inverseBasisMatrix top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame2 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeCoordinates.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inverseBasisMatrix, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def addScaledRowsOn {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p))
    (S : Finset B) : Matrix σ A (ResidueClosureWittVectors p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem addScaledRowsOn_eq_subtype {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p))
    (S : Finset B) : addScaledRowsOn top bot t w S =
        inverseBasisMatrix (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [addScaledRowsOn, inverseBasisMatrix]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem isFrame_addScaledRowsOn {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : ResidueClosureWittVectors p) {w : Matrix σ A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w)
    (S : Finset B) : IsFrame2 (addScaledRowsOn top bot t w S) := by
  rw [addScaledRowsOn_eq_subtype]
  refine isFrame_addScaledRows ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem addScaledRowsOn_insert {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : ResidueClosureWittVectors p) (w : Matrix σ A (ResidueClosureWittVectors p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : addScaledRowsOn top bot t w (insert β S) =
      (addScaledRowsOn top bot t w S).updateRow (top β)
        (addScaledRowsOn top bot t w S (top β) + ((p : ResidueClosureWittVectors p) ^ 0 * t) • addScaledRowsOn top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [addScaledRowsOn, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem add_scaled_rows_eq_of_equal_weights [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n}
    {κ : ℝ} {ζ : PrimePowerCombination W n} (hR : WittFrameCombinationLaws ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
        (top bot : B → σ) (t : ResidueClosureWittVectors p)
    (b : σ × Fin n → ℝ≥0) (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (inverseBasisMatrix top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (addScaledRowsOn top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [addScaledRowsOn]
    | insert β S hβ ih =>
      have hTopNeBot : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [addScaledRowsOn_insert hinj t w hβ, hR.shearMatrix Z _ b (top β) (bot β) 0 t hTopNeBot hDataZ
          (isFrame_addScaledRowsOn hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : inverseBasisMatrix top bot t w = addScaledRowsOn top bot t w Finset.univ := by
    ext α l
    simp only [inverseBasisMatrix, addScaledRowsOn]
  rw [hu]
  exact key _

end SaturationOfEqualPairedWeights

theorem saturation_of_equal_paired_weights : SaturationOfEqualPairedWeights := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hDataZ hw hinj hb
  have hXiInv : ∀ t, ξ Z (inverseBasisMatrix top bot t w) b = ξ Z w b := fun t =>
    SaturationOfEqualPairedWeights.add_scaled_rows_eq_of_equal_weights hR Z w top bot t b hDataZ hw hinj hb
  have hm : pairedMassDifference κ top bot b = 0 := by
    unfold pairedMassDifference
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨PrimeCoordinates.AbcCriteria.constant_lift_has_finite_degree _, ?_, ?_, ?_⟩
  · rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, hXiInv]
  · exact Eventually.of_forall fun t => by rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, hXiInv]
  · simp only [hXiInv, hm, LocalModels.ProjectiveFiltration.extension_basic, LocalModels.ProjectiveFiltration.degree4, LocalModels.ProjectiveFiltration.extendedDegree_constantLift, ENNReal.toReal_zero, sub_zero,
        le_refl]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace SaturatedFiltrationAdditivity

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem paired_mass_difference_add {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    pairedMassDifference κ top bot (a + b) = pairedMassDifference κ top bot a + pairedMassDifference κ top bot b := by
  unfold pairedMassDifference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [EffectiveMixedShimuraModelForm.mass2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem gram_combination_add_right2 {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n} {κ : ℝ} {ζ : PrimePowerCombination W n}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → SampleDomain → ZMod (p ^ n)} {w : Matrix σ A (ResidueClosureWittVectors p)} (hDataZ : Uniform2 (fun ω α => Z α ω))
    (hw : IsFrame2 w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    pairing2 (ξ Z w a) (ξ Z w (b₁ + b₂)) = pairing2 (ξ Z w a) (ξ Z w b₁) + pairing2 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hDataZ hw, hR.gram Z w a _ hDataZ hw, hR.gram Z w a _ hDataZ hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem inner_eq_integral_mul {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n} {κ : ℝ} {ζ : PrimePowerCombination W n}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → SampleDomain → ZMod (p ^ n)} {w : Matrix σ A (ResidueClosureWittVectors p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : ResidueClosureWittVectors p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M}
    (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SaturatedRowWitness ξ κ Z w top bot N s a b₁ c₁) (h₂ : SaturatedRowWitness ξ κ Z w top bot N s a b₂ c₂) :
    pairing2 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b₂ y := by
  have hlim := (LocalModels.ProjectiveFiltration.tendsto_gram_genericFiber c₁ c₂).comp
    (OnePoint.coe_injective (X := PrimeCoordinates.PrimeFieldClosure p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.generic2, h₂.generic2] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hDataZ (SaturationOfEqualPairedWeights.isFrame_addScaledRows hinj _ hw)).symm

end SaturatedFiltrationAdditivity

theorem saturated_filtration_additivity : SaturatedFiltrationAdditivity := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hDataZ hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame2 (inverseBasisMatrix top bot x w) :=
      fun x => SaturationOfEqualPairedWeights.isFrame_addScaledRows hinj x hw
  have hip := SaturatedFiltrationAdditivity.inner_eq_integral_mul hR hDataZ hw hinj h₁ h₂
  have hProduct3 : ∀ t x, c₁.eval2 t = ξ Z (inverseBasisMatrix top bot x w) b₁ → c₂.eval2 t =
      ξ Z (inverseBasisMatrix top bot x w) b₂ →
      (c₁ ⊞₂ c₂).eval2 t = ξ Z (inverseBasisMatrix top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [LocalModels.ProjectiveFiltration.genericFiber_box_of_gram_le c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hDataZ (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hDataZ (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, hProduct3 _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.generic2, h₂.generic2] with t e₁ e₂ using hProduct3 _ _ e₁ e₂
  · have hInj : Function.Injective fun v => residueProjectivePoint (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M,
        LocalModels.ProjectiveFiltration.filtrationScore (Finset.univ.map ⟨_, hInj⟩)
          (Function.extend (fun v => residueProjectivePoint (N v : ZMod p))
            (fun v => ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) fun _ => 0) c =
        ∑ v, c.localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) - c.degree4 := by
      intro c
      rw [LocalModels.ProjectiveFiltration.filtrationScore, Finset.sum_map]
      refine congrArg (· - c.degree4) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => LocalModels.ProjectiveFiltration.localPairing _ y c) (hInj.extend_apply _ (fun _ => 0) v)
    have hsup := LocalModels.ProjectiveFiltration.finiteDegree_box_and_score_le (Finset.univ.map ⟨_, hInj⟩)
      (Function.extend (fun v => residueProjectivePoint (N v : ZMod p))
        (fun v => ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [SaturatedFiltrationAdditivity.paired_mass_difference_add, Finset.sum_congr rfl fun v _ =>
        SaturatedFiltrationAdditivity.gram_combination_add_right2 hR hDataZ (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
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

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def adjacentLevelWeights2 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def twoRowShear {A : Type} (t : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) : Matrix Bool A (ResidueClosureWittVectors p) :=
  inverseBasisMatrix (fun _ : Unit => false) (fun _ => true) t w

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def TwoRowShearBoxIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
      (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix Bool A (ResidueClosureWittVectors p)) (j : Fin n) (N N' s : ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) →
          IsFrame2 w →
      IsUnit (N - N') →
      ξ Z (twoRowShear N w) (adjacentLevelWeights j) ⊞₂ ξ Z (twoRowShear N' w) (adjacentLevelWeights j) =
          ξ Z (twoRowShear s w) (adjacentLevelWeights2 j)

def AdjacentLevelGramIdentities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
      (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix Bool A (ResidueClosureWittVectors p)) (j : Fin n), Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
      norm2 (ξ Z w (adjacentLevelWeights j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      pairing2 (ξ Z w (adjacentLevelWeights j)) (ξ Z w (adjacentLevelWeights2 j)) = 2 * norm2 (ξ Z w (adjacentLevelWeights j)) ^ 2 - κ ∧
      pairing2 (ξ Z w (adjacentLevelWeights2 j)) (ξ Z w (adjacentLevelWeights2 j)) + 4 * norm2 (ξ Z w (adjacentLevelWeights j)) ^ 2 -
        4 * pairing2 (ξ Z w (adjacentLevelWeights j)) (ξ Z w (adjacentLevelWeights2 j)) = 2 * κ

def ScaledDistanceBoundOfGram : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * norm2 z ^ 2 - κ ≤ pairing2 h z → dist h V ≤ c * norm2 z → pairing2 z V = 2 * norm2 z ^ 2 - κ →
    pairing2 V V + 4 * norm2 z ^ 2 - 4 * pairing2 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def TwoRowInterpolationGramLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
      (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → rowInterpolationGramBound ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix Bool A (ResidueClosureWittVectors p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : ResidueClosureWittVectors p),
      Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : ResidueClosureWittVectors p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * norm2 (ξ Z (twoRowShear s w) (adjacentLevelWeights j)) ^ 2 - κ ≤
        pairing2 (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p))
                 (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j))
          (wittResiduePoint s)) (ξ Z (twoRowShear s w) (adjacentLevelWeights j))

def InterpolationDistanceToFirstPair : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : ResidueClosureWittVectors p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        norm2 (u v.succ.succ)

def TwoRowBoundAssembly : Prop := TwoRowShearBoxIdentity → AdjacentLevelGramIdentities → ScaledDistanceBoundOfGram → TwoRowInterpolationGramLowerBound → InterpolationDistanceToFirstPair →
    TwoRowBoundOfRowGramBound

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace AdjacentLevelGramIdentities

variable {n : ℕ}

def blockMinGramPairing (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * blockMinGram Bool n κ x y * b y

def coordinateWeight7 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem blockGramForm_add_left (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    blockMinGramPairing κ (a + a') b = blockMinGramPairing κ a b + blockMinGramPairing κ a' b := by
  simp only [blockMinGramPairing, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem blockGramForm_add_right (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    blockMinGramPairing κ a (b + b') = blockMinGramPairing κ a b + blockMinGramPairing κ a b' := by
  simp only [blockMinGramPairing, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem blockGramForm_coordinate_weights (κ : ℝ) (q r : Bool × Fin n) :
    blockMinGramPairing κ (coordinateWeight7 q) (coordinateWeight7 r) = blockMinGram Bool n κ q r := by
  simp only [blockMinGramPairing, coordinateWeight7, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem adjacentLevelWeights_zero (h : 0 < n) : adjacentLevelWeights (⟨0, h⟩ : Fin n) =
    coordinateWeight7 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights, coordinateWeight7, Fin.ext_iff]

theorem adjacentLevelWeights_succ {k : ℕ} (h : k + 1 < n) :
    adjacentLevelWeights (⟨k + 1, h⟩ : Fin n) = coordinateWeight7 (false, ⟨k + 1, h⟩) + coordinateWeight7
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights, coordinateWeight7, Fin.ext_iff]

theorem primePowerWeight_zero (h : 0 < n) :
    adjacentLevelWeights2 (⟨0, h⟩ : Fin n) = coordinateWeight7 (false, ⟨0, h⟩) + coordinateWeight7 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights2, coordinateWeight7, Fin.ext_iff]

theorem primePowerWeight_succ {k : ℕ} (h : k + 1 < n) :
    adjacentLevelWeights2 (⟨k + 1, h⟩ : Fin n) = (coordinateWeight7 (false, ⟨k + 1, h⟩) + coordinateWeight7
        (true, ⟨k + 1, h⟩)) +
      (coordinateWeight7 (false, ⟨k, by omega⟩) + coordinateWeight7 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights2, coordinateWeight7, Fin.ext_iff]

end AdjacentLevelGramIdentities

open AdjacentLevelGramIdentities in
theorem adjacent_level_gram_identities : AdjacentLevelGramIdentities := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hDataZ hw
  have key : ∀ a b, pairing2 (ξ Z w a) (ξ Z w b) = blockMinGramPairing κ a b := fun a b => hξ.gram Z w a b hDataZ hw
  rw [← inner_self, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [adjacentLevelWeights_zero hj, primePowerWeight_zero hj]
    simp only [blockGramForm_add_left, blockGramForm_add_right, blockGramForm_coordinate_weights]
    simp [blockMinGram]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [adjacentLevelWeights_succ hj, primePowerWeight_succ hj]
    simp only [blockGramForm_add_left, blockGramForm_add_right, blockGramForm_coordinate_weights]
    simp [blockMinGram]
    exact ⟨by ring, by ring, by ring⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory MetricCone

namespace ScaledDistanceBoundOfGram

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_box_le_zero_of_gram_bounds {h z V : X} {c : ℝ≥0} {κ : ℝ} (hH3 : (c + 2) * norm2 z ^ 2 - κ ≤ pairing2 h z)
    (hRegularH : dist h V ≤ c * norm2 z) (hzV : pairing2 z V = 2 * norm2 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := inner_box_left_of_compatible h (c • z) V
  rw [inner_smul_right2] at hy
  have hn := normOf_box_sq (c • z) V
  rw [normOf_smul, inner_smul_left2] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm2 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hRegularH 2
  rw [dist_sq_eq_norm_sq_sub_inner] at hsq
  have hd := dist_sq_eq_norm_sq_sub_inner h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_double_eq_sqrt_of_gram {z V : X} {κ : ℝ} (hGramEq11 : pairing2 V V + 4 * norm2 z ^ 2 - 4 * pairing2 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq_norm_sq_sub_inner V ((2 : ℝ≥0) • z)
  rw [normOf_smul, inner_smul_right2, ← inner_self, inner_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hGramEq11]
  ring_nf

theorem dist_box_scaled_le_dist_double (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_box_smul_same c 2 z]
  simpa using dist_box_eq_of_compatible (c • z) V (c • z) ((2 : ℝ≥0) • z)

end ScaledDistanceBoundOfGram

theorem scaled_distance_bound_of_gram : ScaledDistanceBoundOfGram := by
  intro p _ _ W h z V c κ hH3 hRegularH hzV hGramEq11
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (ScaledDistanceBoundOfGram.dist_box_le_zero_of_gram_bounds hH3 hRegularH hzV) (ScaledDistanceBoundOfGram.dist_box_scaled_le_dist_double z V c)
    _ = √(2 * κ) := by rw [zero_add, ScaledDistanceBoundOfGram.dist_double_eq_sqrt_of_gram hGramEq11]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end
