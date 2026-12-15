/- Reading edition
Establishes summability of join defects, bounds of relative heights by valuations, and
sup, inf and lower estimates for relative heights at each prime. Assembles these with
log-norm formulas into the powered and triangle bounds.
-/

import P.NumberFields.T.TriangleBoundAssemblyInterfaces

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

namespace JoinDefectSummable

theorem localTau_add_eq_rel_lift_sup (A : LocalExpansionData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localMapDefect ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.placeImage ℓ U ⊔ A.B.placeImage ℓ U') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [ArithmeticModel2.localMapDefect, cast, A.B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]

theorem globalMapDefect_join_ne_top (A : LocalExpansionData) {U U' : A.M.Sub Unit} (hU : A.Generated U) (hU' : A.Generated U') :
    A.B.globalMapDefect (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') ≠ ∞ :=
  A.dg.summable _ _ (SubmoduleModel.Generated.blockSum hU hU')

theorem ne_top_of_weighted_tsum {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summable_of_weighted_tsum {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end JoinDefectSummable

open JoinDefectSummable in
theorem summable_log_mul_local_join_defect : JoinDefectSummable := by
  intro A U U' hU hU'
  have h := globalMapDefect_join_ne_top A hU hU'
  simp only [ArithmeticModel2.globalMapDefect, localTau_add_eq_rel_lift_sup] at h
  exact ⟨ne_top_of_weighted_tsum h, summable_of_weighted_tsum h⟩

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

theorem away_bound_of_summable (h : JoinDefectSummable) : JoinDefectAwayBound := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.localJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.localJoinDefect ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold ArithmeticModel2.joinDefectAwayFrom ArithmeticModel2.joinDefect
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory

namespace RelHeightUpper

theorem rel_split_of_le {T : Closed2} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_left X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.rel_sup_left Y W,
    sup_comm X W, T.rel_sup_eq_right_of_le (le_sup_right : W ≤ Y ⊔ W) X]

end RelHeightUpper

theorem rel_height_le_val_mul : RelHeightUpper := by
  intro A ℓ a U U' ha
  have hY : A.B.placeImage ℓ (U ⊓ U') ≤ A.B.placeImage ℓ U := (A.B.placeImage ℓ).mono inf_le_left
  have hY' : A.B.placeImage ℓ (U ⊓ U') ≤ A.B.placeImage ℓ U' := (A.B.placeImage ℓ).mono inf_le_right
  have split := RelHeightUpper.rel_split_of_le hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.bracket2 ℓ).T.o)
  rw [A.B.rel_scalar ℓ a U ha, A.B.rel_scalar ℓ a _ ha] at split
  have finite : (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U)
      (A.B.placeImage ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.bracket2 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteRankModel.dim_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteRankModel.dim_nonneg _))] at real
  calc A.B.frobeniusRelativeValue ℓ a U U'
      ≤ ((A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U)
          (A.B.placeImage ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.bracket2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.bracket2 ℓ).T.rel_anti_right _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValuedLattice.rel U U' := by
        rw [ValuedLattice.rel, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, mul_sub]
        linarith

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

namespace RelHeightSup

theorem toReal_le_add_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem rel_frobeniusLift_sup_op_ne_top {A₀ : ArithmeticModel} {F : Type} [Field F] [NumberField F] (B : ArithmeticModel2 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.placeImage ℓ U) (B.placeImage ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MeasuredSystem2.rel_anti_right _ _ le_sup_right)
  rw [B.rel_scalar ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end RelHeightSup

open RelHeightSup in
theorem rel_height_sup_of_summable : JoinDefectSummable → RelHeightSup := by
  intro h A ℓ a U U' V ha hU hU'
  unfold ArithmeticModel2.frobeniusRelativeValue ArithmeticModel2.localJoinDefect
  exact toReal_le_add_three (LocalRelations.rel_le_add_add_rel_sup _ _ _ _)
    (rel_frobeniusLift_sup_op_ne_top A.B ℓ ha U V) (rel_frobeniusLift_sup_op_ne_top A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace RelHeightInf
variable {T : Closed2}

theorem rel_inf_right_le2 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle X (X ⊓ Y') _).trans ?_
  rw [T.rel_refl, add_comm]
  exact add_le_add (T.rel_inf_le X Y Y') le_rfl

theorem rel_sup_inf_le_rel_of_modular {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (val_sup_add_val_inf2 : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_add_rel_eq_rel_sup_add_rel_inf (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_left, T.rel_sup_left, ← sup_sup_distrib_right, T.rel_sup_left,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_left, ← val_sup_add_val_inf2, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_mono_left le W)
  have hKey := T.rel_triangle B (S ⊔ S') W
  rw [key, add_comm] at hKey
  exact (ENNReal.add_le_add_iff_right fin).1 hKey

end RelHeightInf

open RelHeightInf in
theorem rel_height_inf_of_summable (hb : LiftInfCompat) (h : JoinDefectSummable) : RelHeightInf := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.rel_scalar ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * FiniteRankModel.size2 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FiniteRankModel.dim_nonneg S)
  have val_sup_add_val_inf2 : (A.B.pl ℓ).T.rel (A.B.placeImage ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ U ⊓ A.B.placeImage ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FiniteRankModel.dim_sup_add_dim_inf]
  have hRelSub : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.placeImage ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.rel_anti_right _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle (A.B.placeImage ℓ V)
      ((A.B.placeImage ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.placeImage ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_inf_right_le2 _ _ _) (rel_sup_inf_le_rel_of_modular ((A.B.placeImage ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) val_sup_add_val_inf2)))
  rw [← hb A ℓ U U'] at bound
  unfold ArithmeticModel2.frobeniusRelativeValue ArithmeticModel2.localJoinDefect
  rw [← ENNReal.toReal_add (hRelSub _ _) (hRelSub _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hRelSub _ _, hRelSub _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hRelSub _ _, hRelSub _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory ArithmeticCore.NumberFields

namespace RelHeightLower

private theorem rel_split_of_le {T : Closed2} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_left B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.rel_sup_left, sup_comm B,
    T.rel_sup_eq_right_of_le le_sup_right]

private theorem scaled_diff_le_rel_sum {T : Closed2} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := rel_split_of_le le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using LocalRelations.rel_le_add_add_rel_sup B S S' (S' ⊔ W)

end RelHeightLower

open RelHeightLower in
theorem rel_height_lower_of_summable (h : JoinDefectSummable) : RelHeightLower := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.placeImage ℓ U' ≤ A.B.placeImage ℓ (U ⊔ U') := (A.B.placeImage ℓ).monotone le_sup_right
  have hLiftLeLiftSup : A.B.placeImage ℓ U ≤ A.B.placeImage ℓ (U ⊔ U') := (A.B.placeImage ℓ).monotone le_sup_left
  have key := scaled_diff_le_rel_sum (S := A.B.placeImage ℓ U) le hc (FiniteRankModel.dim_nonneg U')
      (A.B.rel_scalar ℓ a (U ⊔ U') ha)
    (A.B.rel_scalar ℓ a U' ha)
  have hRelLiftSupFinite : T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.placeImage ℓ U ⊔ A.B.placeImage ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelLiftSupWFinite : T.rel (A.B.placeImage ℓ U) (A.B.placeImage ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_mono_left hLiftLeLiftSup _).trans (T.rel_anti_right _ le_sup_right))
    exact (A.B.rel_scalar ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelLiftSupWFinite, hRelLiftSupFinite⟩),
    ENNReal.toReal_add hRelLiftSupWFinite hRelLiftSupFinite] at key
  rw [ValuedLattice.rel_eq_val_sup_sub, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  exact key

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields

namespace LogNormFormula

theorem log_eq_sum_padicVal (n : ℕ) :
    Real.log n = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValInt_eq_natAbs (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem integerLogHeight_of_ne_zero2 {z : ℤ} (hz : z ≠ 0) : integerLogHeight z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [integerLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end LogNormFormula

open LogNormFormula in
theorem algebra_norm_bound : LogNormFormula := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hNormSumEq : logNorm2 a = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [logNorm2, integerLogHeight_of_ne_zero2 hz, log_eq_sum_padicVal, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValInt_eq_natAbs, mul_div_assoc]
  refine ⟨hNormSumEq, ?_⟩
  rw [logNormAwayFrom, hNormSumEq]
  by_cases hq : q ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hNormValuationZero : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValInt_eq_natAbs]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hNormValuationZero]
    simp

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

namespace PoweredBoundAssembly

theorem log_mul_padicVal_norm_div_nonneg {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end PoweredBoundAssembly

open PoweredBoundAssembly in
theorem assemble_powered_bound : PoweredBoundAssembly := by
  intro le hStep A q a U U' ha
  have hsum := (hStep A.F q a ha).1
  have hrel : 0 ≤ ValuedLattice.rel U U' := ValuedLattice.rel_nonneg U U'
  refine ⟨?_, ?_⟩
  · unfold ArithmeticModel2.relativeHeightAwayFrom
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold ArithmeticModel2.relativeHeightAwayFrom
    calc _ ≤ ∑ ℓ ∈ (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                ValuedLattice.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (log_mul_padicVal_norm_div_nonneg ℓ a) hrel)

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end
