/- Reading edition
Reduces auxiliary Witt rows to integral rows by column scaling and bounds their
combination distances by four times the continuity constant times the square root of the
coordinate discrepancy measure.
-/

import P.NumberFields.W.WittRowDistanceAndFrameContinuityPart2
import P.NumberFields.T.TeichmullerColumnLabelSymmetryPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace AuxiliaryWittRowDistanceBound

variable {p : ℕ} [Fact p.Prime]

theorem dist_valPreservingAut_smul {L : Type*} [CompleteValuedLattice L] (e :
    AuxiliaryTheory.CoordinateModels.ValPreservingAut L) (x y : Filtration2 L) :
    dist (e • x) (e • y) = dist x y :=
  Filtration2.dist_map_eq_of_inner_eq _ _ _ (AuxiliaryTheory.CoordinateModels.ValPreservingAut.inner_smul_smul e x y)

def integerPairRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem integralBlockRow_eval {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((integerPairRow b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [integerPairRow, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem nondegenerate_integral_block_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → SampleDomain → ZMod q} (hY : Uniform2 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    Uniform2 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem nondegenerate_unit_family {q : ℕ} [NeZero q] {E : SampleDomain → ZMod q} (hE : Uniform2 E) :
    Uniform2 fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem is_frame_single_row_of_coeff_zero_ne_zero {C : Type} (w : Matrix Unit C (ResidueClosureWittVectors p))
    (x : C) (h : (w () x).coeff 0 ≠ 0) : IsFrame2 w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem combination_integralBlockRow {W : PrimeCoordinates.ResidueClosureModel p} [NeZero p] {n : ℕ} {ζ :
    PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}
    (rule : WittFrameCombinationLaws ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → SampleDomain → ZMod (p ^ n)} (hY : Uniform2 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((integerPairRow b l d).map (Int.cast : ℤ → ResidueClosureWittVectors p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := nondegenerate_unit_family (nondegenerate_integral_block_sum hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((integerPairRow b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => integralBlockRow_eval b l d (fun x => Y x ω) u
  have pull := rule.pull Y (integerPairRow b l d) (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) a hY
    (by simpa only [integralBlockRow_eval] using hU)
    (is_frame_single_row_of_coeff_zero_ne_zero _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem entropy_affine_diff_le {q : ℕ} {U X X' : SampleDomain → ZMod q} (hX : PrimeCoordinates.Loc X) (hX' :
    PrimeCoordinates.Loc X') (d : ℤ) :
    PrimeCoordinates.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ PrimeCoordinates.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact PrimeCoordinates.entropy_le_of_measurable ((hX.pair2 hX').of_determined fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem dist_integralBlockRow_le {W : PrimeCoordinates.ResidueClosureModel p} [NeZero p] {n : ℕ} {ζ :
    PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : WittFrameCombinationLaws ζ ξ κ) (hz : PrimePowerCombinationLaws ζ κ κ₁ l) {A B : Type}
        [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → SampleDomain → ZMod (p ^ n)} {V : B → SampleDomain → ZMod (p ^ n)}
    (hY : Uniform2 fun ω α => Sum.elim Z V α ω) (hY' : Uniform2 fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((integerPairRow b k d).map (Int.cast : ℤ → ResidueClosureWittVectors p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((integerPairRow b k d).map (Int.cast : ℤ → ResidueClosureWittVectors p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(PrimeCoordinates.H fun ω => Z k ω - Z' k ω) := by
  rw [combination_integralBlockRow rule hY, combination_integralBlockRow rule hY']
  refine (hz.mod _ _ _ (nondegenerate_integral_block_sum hY b k d) (nondegenerate_integral_block_sum hY' b k d)).trans ?_
  have hLocal : PrimeCoordinates.Loc fun ω => Z k ω := hY.1.of_determined fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : PrimeCoordinates.Loc fun ω => Z' k ω := hY'.1.of_determined fun ω ω' e => congrFun e (Sum.inl k)
  have hH := entropy_affine_diff_le (U := V b) hLocal hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem auxiliaryWittRow_zero {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    teichmullerPairRow b k c (0 : PrimeCoordinates.PrimeFieldClosure p) = (integerPairRow b k 0).map (Int.cast : ℤ →
        ResidueClosureWittVectors p) := by
  ext u x
  rcases x with x | x <;> simp [teichmullerPairRow, integerPairRow, Pi.single_apply]

theorem scale_auxiliaryWittRow_eq_smul {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    scaleWittColumn (Sum.inr b) t (teichmullerPairRow b k c (t : PrimeCoordinates.PrimeFieldClosure p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p) * (integerPairRow b k ((p :
          ℤ) ^ c)).map (Int.cast : ℤ → ResidueClosureWittVectors p) u x := by
  ext u x
  rcases x with x | x <;> simp [teichmullerPairRow, integerPairRow, scaleWittColumn, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end AuxiliaryWittRowDistanceBound

open AuxiliaryWittRowDistanceBound TeichmullerDiagonalSymmetry in
theorem auxiliary_witt_row_distance_bound : AuxiliaryWittRowDistanceBound := by
  intro hRule p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hMeasurable b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [auxiliaryWittRow_zero]
    exact dist_integralBlockRow_le rule hz hY hY' b k 0 j
  set tUnit : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set r := (integerPairRow b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → ResidueClosureWittVectors p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hMeasurable b
  have hIntR : IsFrame2 (teichmullerPairRow b k c t) := is_frame_single_row_of_coeff_zero_ne_zero _ (Sum.inr b)
      (by simp [teichmullerPairRow])
  have hIntRPrime : IsFrame2 r := is_frame_single_row_of_coeff_zero_ne_zero _ (Sum.inr b) (by simp [r, integerPairRow])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => tUnit.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → SampleDomain → ZMod (p ^ n)}, (Uniform2 fun ω α => Y α ω) →
      ξ Y (scaleWittColumn (Sum.inr b) tUnit (teichmullerPairRow b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (tUnit : PrimeCoordinates.PrimeFieldClosure p) from rfl, scale_auxiliaryWittRow_eq_smul]
    exact rule.unit _ _ _ _ hY hIntRPrime hu
  set T := fun D => AuxiliaryTheory.CoordinateModels.unitAction2 (N.tor p D (inverseFrobeniusUnit D tUnit))
  have hIndep : ∀ {Y : A ⊕ B → SampleDomain → ZMod (p ^ n)}, (Uniform2 fun ω α => Y α ω) →
      ColumnTorusCompatibility ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, ControlledApprox (T D • ξ Y (teichmullerPairRow b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (teichmullerPairRow b k c t) a tUnit hIntR
  obtain ⟨c₁, h₁⟩ := hIndep hY hN
  obtain ⟨c₂, h₂⟩ := hIndep hY' hN'
  have hDistLe : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → ControlledApprox y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hRule p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hDBound, hNondeg, hDNonneg, hDConditions⟩ := (h₁.and (h₂.and ((eventually_div_prime_pow_le (p := p) c₁ (half_pos hε)).and
    (eventually_div_prime_pow_le (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistLe _ _ _ (half_pos hε).le (hDBound.mono hDNonneg)
  have d₂ := hDistLe _ _ _ (half_pos hε).le (hNondeg.mono hDConditions)
  have bound := dist_integralBlockRow_le rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← dist_valPreservingAut_smul (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (teichmullerPairRow b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (teichmullerPairRow b k c t) a)]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
