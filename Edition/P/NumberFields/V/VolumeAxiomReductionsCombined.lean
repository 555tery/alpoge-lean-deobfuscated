/- Reading edition
Defines a volume functional for integer matrices acting on submodules and its axioms.
Derives local defect multiplicativity, scaling, splitting and congruence from Frobenius
lift compatibility, and shows that degrees vanish on extreme submodules.
-/

import P.NumberFields.A.ArithmeticSectionDegreeStatements

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def mapDegreeDefect3 (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (intMatrixCast A.F t)) +
    A.B.tau2 t S

def frobeniusLiftCompat : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.placeImage ℓ (⊤ : A.M.Sub ι) = (A.bracket2 ℓ).T.o.pow ι ∧ A.B.placeImage ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.placeImage ℓ (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 t ⊥ ∧
    (A.B.placeImage ℓ S).map t ≤ A.B.placeImage ℓ (S.map (intMatrixCast A.F t))

def LocalDefectMul : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.localMapDefect ℓ (s * t) S + A.B.localMapDefect ℓ t (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.localMapDefect ℓ s (S.map (intMatrixCast A.F t)) + A.B.localMapDefect ℓ t S

def LocalDefectSmul : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.localMapDefect ℓ (q • t) S =
      A.B.localMapDefect ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteRankModel.size2 (S.map (intMatrixCast A.F t)))

def LocalDefectSplit : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.localMapDefect ℓ t S = 0

def LocalDefectCongr : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → A.B.localMapDefect ℓ t S =
        A.B.localMapDefect ℓ t' S

def DegBotTopZero : Prop :=
  ∀ (A : LocalExpansionData) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def VolumeMul : Prop :=
  ∀ (A : LocalExpansionData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toEquivariantModel.Generated S →
    mapDegreeDefect3 A S (s * t) + mapDegreeDefect3 A (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      mapDegreeDefect3 A S t + mapDegreeDefect3 A (S.map (intMatrixCast A.F t)) s

def VolumeBoundOfLeftInv : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toEquivariantModel.Generated S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    mapDegreeDefect3 A S g ≤ FiniteRankModel.size2 S * Real.log q + logRowSupport g

def VolumeProjBound : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toEquivariantModel.Generated X →
    mapDegreeDefect3 A X (projLeft ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def VolumeSmulIncl : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toEquivariantModel.Generated K → q ≠ 0 →
    mapDegreeDefect3 A K (q • inclRight κ ι) = FiniteRankModel.size2 K * Real.log |(q : ℝ)|

def VolumeCongr : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → mapDegreeDefect3 A S t = mapDegreeDefect3 A S t'

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalDefectMul
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem map_inf_ker_of_stabilizer (A : LocalExpansionData) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F s) ⊥ := by
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]

end LocalDefectMul

open LocalDefectMul in
theorem local_defect_mul_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectMul := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (placeImage A ℓ t S).2.2.2
  have hK : A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleModel.Sub.comap2 s ⊥ ⊓ (A.B.placeImage ℓ S).map t =
      (A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 (s * t) ⊥).map t := by
    rw [← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.localMapDefect ℓ (s * t) S = A.B.localMapDefect ℓ s (S.map (intMatrixCast A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.placeImage ℓ (S.map (intMatrixCast A.F t))).map s) (((A.B.placeImage ℓ S).map t).map s) := by
    rw [ArithmeticModel2.localMapDefect, castMatrix_mul, ← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2]
    exact (A.B.pl ℓ).T.rel_add (SubmoduleModel.Sub.map_mono2 s hXY) (placeImage A ℓ s (S.map (intMatrixCast A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_eq_rel_map_add_rel_kernel s hXY
  rw [← (A.B.pl ℓ).T.rel_refl (_ ⊓ _), hK] at h₂
  have h₃ : A.B.localMapDefect ℓ t (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleModel.Sub.comap2 s ⊥)
        ((A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 (s * t) ⊥).map t) := by
    rw [ArithmeticModel2.localMapDefect, map_inf_ker_of_stabilizer, (placeImage A ℓ s (S.map (intMatrixCast A.F t))).2.2.1,
        (placeImage A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates SubmoduleModel SubmoduleModel.Sub

namespace LocalDefectSmul
variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_map_lift_shift (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hKernelEq : A.B.placeImage ℓ (S ⊓ comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.placeImage ℓ S ⊓ comap2 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.bracket2 ℓ).T.rel ((A.B.placeImage ℓ S).map t) ((A.bracket2 ℓ).T.scale2 ϑ ((A.B.placeImage ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteRankModel.size2 (S.map (intMatrixCast A.F t))) := by
  have e := SubmoduleGrowthTheory.rel_map_shift_add_kernel_growth t (A.B.pure2 ℓ S).1 (hKernelEq ▸ (A.B.pure2 ℓ _).1) h
  rw [← hKernelEq, (A.B.pure2 ℓ S).2, (A.B.pure2 ℓ _).2, FiniteRankModel.dim_eq_map_add_ker (intMatrixCast A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteRankModel.dim_nonneg _)) (mul_nonneg h (FiniteRankModel.dim_nonneg _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end LocalDefectSmul

theorem local_defect_smul_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectSmul := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : intMatrixCast A.F (q • t) = (q : A.F) • intMatrixCast A.F t := by
    ext
    simp [intMatrixCast]
  have hC := (A.bracket2 ℓ).T.mapMem t _ (A.B.pure2 ℓ S).1.1
  have e' : (A.B.placeImage ℓ S).map (q • t) = (A.bracket2 ℓ).T.scale2 (padicValInt ℓ q) ((A.B.placeImage ℓ S).map t) := by
    rw [← A.B.shiftOverlap ℓ _ hC q hq, Sub.map_map2, Matrix.smul_mul, Matrix.one_mul]
  rw [ArithmeticModel2.localMapDefect, e, map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    (A.bracket2 ℓ).T.rel_add (map_smul_matrix_le q t _) (placeImage A ℓ t S).2.2.2, e',
    LocalDefectSmul.rel_map_lift_shift A ℓ t S (placeImage A ℓ t S).2.2.1 (Nat.cast_nonneg _), ArithmeticModel2.localMapDefect]

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates SubmoduleModel SubmoduleModel.Sub

theorem local_defect_split_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectSplit := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : intMatrixCast A.F s * intMatrixCast A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intMatrixCast A.F t * intMatrixCast A.F s = intMatrixCast A.F (1 - t * s) := by
    ext i j
    simp [intMatrixCast, Matrix.mul_apply, Matrix.one_apply]
  have hCompat : S.map (intMatrixCast A.F t) = (⊤ ⊓ S.comap2 (intMatrixCast A.F s)) ⊓ Sub.comap2
      (intMatrixCast A.F (1 - t * s)) ⊥ := by
    rw [map_eq_inf_comap_of_leftInverse hc, top_inf_eq, inf_comm, e]
  have hMapLe : A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) ≤ (A.B.placeImage ℓ S).map t := by
    rw [hCompat, (placeImage A ℓ (1 - t * s) _).2.2.1, A.B.frobeniusLift_comap, map_eq_inf_comap_of_leftInverse h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.bracket2 ℓ).T.rel_eq_zero_of_le hMapLe

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalDefectCongr

theorem intMatrixCast_sub2 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    intMatrixCast R (t - t') = intMatrixCast R t - intMatrixCast R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem lift_le_ker_sub (placeImage : frobeniusLiftCompat) (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ)) :
    A.B.placeImage ℓ S ≤ SubmoduleModel.Sub.comap2 (t - t') ⊥ := by
  rw [← intMatrixCast_sub2] at h
  have hKernelEq := (placeImage A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hKernelEq
  rw [hKernelEq]
  exact inf_le_right

end LocalDefectCongr

theorem local_defect_congr_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectCongr := by
  intro A ℓ ι κ _ _ t t' S h
  rw [ArithmeticModel2.localMapDefect, ArithmeticModel2.localMapDefect, MatrixAndDegreeTheory.map_eq_of_le_ker_sub h,
    MatrixAndDegreeTheory.map_eq_of_le_ker_sub (LocalDefectCongr.lift_le_ker_sub placeImage A ℓ h)]

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace DegBotTopZero

variable (A : LocalExpansionData)

private theorem equivMatrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    equivMatrix A.F e * equivMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [equivMatrix, Ne.symm hk])
    (by simp)]
  simp [equivMatrix, Matrix.one_apply, eq_comm]

theorem deg_bot_congr {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleModel.Sub.map_bot2 (equivMatrix A.F e), A.dg.reindex e ⊥ (SubmoduleModel.Generated.bot ι)]

theorem deg_top_congr_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleModel.Sub.map_top_of_rightInverse (equivMatrix_mul_symm A e), A.dg.reindex e ⊤ (SubmoduleModel.Generated.top ι)]

theorem deg_bot_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SubmoduleModel.Sub.prod_bot_bot, A.dg.blockSum _ _ (SubmoduleModel.Generated.bot ι) (SubmoduleModel.Generated.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.deg_bot
  rw [unit, add_zero]

theorem deg_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SubmoduleModel.Sub.prod_top_top, A.dg.blockSum _ _ (SubmoduleModel.Generated.top ι) (SubmoduleModel.Generated.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.deg_top
  rw [unit, add_zero]

theorem deg_bot_top_fin_zero (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_bot_sum_unit, deg_bot_congr A (Equiv.emptySum (Fin 0) Unit), ← deg_top_sum_unit,
      deg_top_congr_equiv A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.deg_bot, A.deg_top⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← deg_bot_congr A e, deg_bot_sum_unit, ← deg_top_congr_equiv A e, deg_top_sum_unit]
    exact ih

end DegBotTopZero

theorem deg_bot_top_zero : DegBotTopZero := fun A ι _ => by
  rw [DegBotTopZero.deg_bot_congr A (Fintype.equivFin ι),
      DegBotTopZero.deg_top_congr_equiv A (Fintype.equivFin ι)]
  exact DegBotTopZero.deg_bot_top_fin_zero A _

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace VolumeMul

variable {A : LocalExpansionData} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) =
    intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem kernel_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ) := by
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, inf_assoc, ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq]

theorem map_inf_ker_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F s) (⊥ : A.M.Sub μ) := by
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]

theorem map_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F (s * t)) = (S.map (intMatrixCast A.F t)).map (intMatrixCast A.F s) := by
  rw [castMatrix_mul, SubmoduleModel.Sub.map_map2]

theorem tau_eq_toReal {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalMapDefect t S ≠ ∞) :
    A.B.tau2 t S = (A.B.globalMapDefect t S).toReal := by
  rw [ArithmeticModel2.globalMapDefect, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), ArithmeticModel2.tau2]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem tau_add_eq_primeLogSum_toReal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toEquivariantModel.Generated S) (hS' : A.B.toEquivariantModel.Generated S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.tau2 t S + A.B.tau2 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.localMapDefect ℓ t S + A.B.localMapDefect ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [tau_eq_toReal h, tau_eq_toReal h', ← ENNReal.toReal_add h h', ArithmeticModel2.globalMapDefect, ArithmeticModel2.globalMapDefect,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem tau_mul_add_tau_kernel (mul : LocalDefectMul) {S : A.M.Sub ι} (hS : A.B.toEquivariantModel.Generated S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.tau2 (s * t) S + A.B.tau2 t (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.tau2 s (S.map (intMatrixCast A.F t)) + A.B.tau2 t S := by
  have hK : A.B.toEquivariantModel.Generated (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    SubmoduleModel.Generated.inf hS (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot μ))
  rw [tau_add_eq_primeLogSum_toReal hS hK, tau_add_eq_primeLogSum_toReal (SubmoduleModel.Generated.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end VolumeMul

theorem volume_mul_of_local_mul (mul : LocalDefectMul) : VolumeMul := by
  intro A ι κ μ _ _ _ s t S hS
  have := VolumeMul.tau_mul_add_tau_kernel mul hS s t
  simp only [mapDegreeDefect3, VolumeMul.kernel_kernel_mul, VolumeMul.map_inf_ker_mul, VolumeMul.map_mul2]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem volume_congr_of_local_congr : LocalDefectCongr → VolumeCongr := by
  intro congr A ι κ _ _ t t' S h
  have hValueEq : A.B.tau2 t S = A.B.tau2 t' S := by
    unfold ArithmeticModel2.tau2
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold mapDegreeDefect3
  rw [MatrixAndDegreeTheory.inf_ker_eq_of_le_ker_sub h, MatrixAndDegreeTheory.map_eq_of_le_ker_sub h, hValueEq]

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end
