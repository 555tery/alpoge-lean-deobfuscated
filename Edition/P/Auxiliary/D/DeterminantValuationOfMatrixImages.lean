/- Reading edition
Shows that injective integer matrices preserve relative values and computes the relative
value of a nonsingular matrix image using the ℓ-adic valuation of its determinant.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms
public import P.Auxiliary.S.ShiftedUnitsAndSaturatedGrowth
import P.Auxiliary.I.IntegerMatrixInverseInduction

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleGrowthTheory
open SubmoduleModel SubmoduleModel.Sub
variable (A : ArithmeticModel) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem inf_ker_nonzero_smul_one_eq_bot [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSubmoduleModel.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap2 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((tensor_pow_le_tensor_pow_iff (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.shiftOverlap ℓ _ hK q hq, shift_bot]
  exact map_le_iff_le_comap3.2 inf_le_right
theorem inf_ker_eq_bot_of_mulVec_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSubmoduleModel.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap2 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := exists_left_inverse_mul_scalar ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (inf_ker_nonzero_smul_one_eq_bot A ℓ hq hX).le)
  rw [← e, ← comap_comap2]
  exact comap_mono2 t bot_le
theorem rel_map_of_mulVec_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSubmoduleModel.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_map_of_inf_kernel_eq_bot t (inf_ker_eq_bot_of_mulVec_injective A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem mulVec_injective_of_det_ne_zero2 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem rel_base_map_eq_add_of_det_ne_zero {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSubmoduleModel.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (map_mono2 p h) (map_pow_le p _),
    rel_map_of_mulVec_injective A ℓ (mulVec_injective_of_det_ne_zero2 hp) (base_pow_mem_closed _) hY]
theorem rel_base_smul_one_eq_padicValInt {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.shiftOverlap ℓ _ (base_pow_mem_closed _) q hq, rel_base_shifted_unit _ (Nat.cast_nonneg _)]
  simp
theorem map_pow_diagonal_update {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap2 (coordinateMatrix R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      act2 M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arithmeticAction_apply, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (map_pow_le _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, mem_step_iff_fixed.2 fun _ => mem_step_iff_fixed.1 hx i, ?_⟩
    funext u
    simp [arithmeticAction_smul_apply, arithmeticAction_one_apply, coordinateMatrix_action, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), mem_step_iff_fixed.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using mem_step_iff_fixed.1 hz ()
      · simpa [hk] using mem_step_iff_fixed.1 hy k
    · have := congrFun e ()
      simp only [arithmeticAction_smul_apply, arithmeticAction_one_apply, coordinateMatrix_action, Pi.smul_apply] at this
      simp [hact, this]
theorem rel_base_map_eq_padicValInt_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← map_map2, rel_base_map_eq_add_of_det_ne_zero A ℓ ha ((A.pl ℓ).T.mapMem b _ (base_pow_mem_closed _)) (map_pow_le b _)]
  refine matrix_induction_det_ne_zero (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.map_one2, MeasuredSystem.rel_self]
  · have hsplit : coordinateMatrix ℤ (fun _ : Unit => i) * (coordinateMatrix ℤ fun _ : Unit => i).transpose = 1 :=
      coordinateMatrix_mul_transpose (Function.injective_of_subsingleton _)
    rw [map_pow_diagonal_update, MeasuredSystem.rel_refl, ← MeasuredSystem.rel_map_eq_rel_comap, map_pow2 hsplit,
        rel_base_smul_one_eq_padicValInt A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [map_pow2 hinv, MeasuredSystem.rel_self, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end AuxiliaryTheory.SubmoduleGrowthTheory
