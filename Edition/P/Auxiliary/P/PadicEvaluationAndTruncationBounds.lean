/- Reading edition
Combines divisibility formulas for evaluation, truncation, and multiplication by the
variable to derive local relative dimension estimates under shift invariance.
-/

module

public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.P.PadicCongruenceAndScalingEstimates

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub Closed2 LocalModels ArithmeticModel

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := evalRow (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := multMatrix X n n

theorem ev_apply (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [evalRow]
theorem mult_matrix_X_apply {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    multMatrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [multMatrix, ← pow_succ', coeff_X_pow]
theorem cast_ev (u : ℤ) (e : ℕ) : intMatrixCast ℚ (ev u e) = evalRow ((u : ℚ), 1) e := by
  ext k i
  simp [evalRow]
theorem cast_shift (n : ℕ) : intMatrixCast ℚ (shift n) = multMatrix X n n := by
  ext r i
  simp [mult_matrix_X_apply]
theorem cast_trunc (n e : ℕ) : intMatrixCast ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem dvd_ev_sub_ev_zero (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [ev_apply, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem pow_dvd_pow_sub_truncated_sum (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem pow_dvd_ev_sub_ev_mul_trunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, ev_apply, trunc] using pow_dvd_pow_sub_truncated_sum u n i
theorem pow_dvd_ev_mul_scalar_sub_shift (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := pow_dvd_pow_sub_truncated_sum u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ev_apply, mult_matrix_X_apply, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem map_inf_comap_le_of_column_maps_le {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).comap2 (coordinateMatrix R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act2 M.W c x = ∑ j, act2 M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [arithmeticAction_apply]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hx j hj), rfl⟩

theorem map_shift_sigma_tensor_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (productSub fun j : Fin n => U (j + (i + 1))).map (multMatrix X n n) ≤ productSub fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff _ _).2 fun r => ?_
  have e : (fun _ : Unit => act2 M.W (multMatrix (X : K[X]) n n) x r) =
      ∑ j, multMatrix (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [arithmeticAction_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mult_matrix_X_apply]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (mem_sigmaTensor_iff _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : ArithmeticModel} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_real (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem eval_rel_le_sectionMassDefect (Γ : A.M.Sub (Fin e)) (hlg : FiniteRankModel.size2 (commutant_bound_of_pow_sub
    (ev u e) Γ) = FiniteRankModel.size2 (commutant_bound_of_pow_sub (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.placeImage ℓ (commutant_bound_of_pow_sub (ev u e) Γ)) ((A.placeImage ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) (A.placeImage ℓ (commutant_bound_of_pow_sub (ev u e) Γ))) ≤ n *
          A.localMapDefect ℓ (ev 0 e) Γ := by
  have hΓ := (A.pure2 ℓ Γ).1
  refine (rel_scaled_nat_mul_le (A.pure2 ℓ _).1.1 ((A.pl ℓ).T.mapMem _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_eq_of_sup_scaled_eq (A.pure2 ℓ _).1 (A.pure2 ℓ (commutant_bound_of_pow_sub (ev 0 e) Γ)).1
    (by rw [(A.pure2 ℓ _).2, (A.pure2 ℓ _).2, hlg]) (A.map_frobenius_lift2 ℓ _ Γ) (A.map_frobenius_lift2 ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) hu (dvd_ev_sub_ev_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) hu (fun k i =>
          dvd_sub_comm.1 (dvd_ev_sub_ev_zero u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.rel_anti_right _ le_sup_left

theorem map_ev_le_of_trunc_le {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hIndexJ : commutant_bound_of_pow_sub (trunc ℤ n e) Γ ≤ H) :
    (A.placeImage ℓ Γ).map (ev u e) ≤ (A.placeImage ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padic_val_int_pow_real]
  refine (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) (pow_ne_zero n hu) (pow_dvd_ev_sub_ev_mul_trunc u n)
      (A.pure2 ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.map_map2]
  exact map_mono2 _ ((A.map_frobenius_lift2 ℓ _ Γ).trans ((A.placeImage ℓ).mono hIndexJ))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (hIdealNeZero : ∀ i : ℕ, (A.pl ℓ).T.scale2 (i * padicValInt ℓ u) (A.placeImage ℓ (U i)) ≤ 𝔫)
include mono top hIdealNeZero

theorem eval_rel_bound_of_shift_stable {H : A.M.Sub (Fin n)} (hN : commutant_bound_of_pow_sub (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.placeImage ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 (M := A.M) (H ⊓ productSub fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ productSub fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, sigmaTensor_top, inf_top_eq]
  have low : (A.pl ℓ).T.scale2 (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_int_pow_real, ← lift_top2, ← top]
    exact hIdealNeZero n
  have h := rel_chain_le_growth_increment (H := fun i => A.placeImage ℓ (F i)) (Z := 𝔫.comap2 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.pure2 ℓ _).1)
    (fun i => (A.placeImage ℓ).mono (inf_le_inf_left H (sigmaTensor_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.pure2 ℓ _).2, (A.pure2 ℓ _).2, last, ← MeasuredSystem.rel_map_eq_rel_comap] at h
  ·
    refine ((A.placeImage ℓ).mono inf_le_right).trans (map_le_iff_le_comap2.1 ?_)
    rw [lift_sigmaTensor]
    refine map_inf_comap_le_of_column_maps_le _ _ fun j => ?_
    rw [ev_apply, A.shiftOverlap ℓ _ (A.pure2 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_real]
    exact hIdealNeZero j
  ·
    have pure := (A.pure2 ℓ (F (i + 1))).1
    rw [← A.shiftOverlap ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le_sup _ _ _).trans (sup_le_sup ((A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).mono ?_))
        (map_le_iff_le_comap2.1 ?_))
    · refine (map_inf_le2 _ _ _).trans (inf_le_inf hN ?_)
      rw [cast_shift]
      exact map_shift_sigma_tensor_le U n i
    · rw [Sub.map_map2]
      refine (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) (pow_ne_zero n hu)
          (pow_dvd_ev_mul_scalar_sub_shift u) pure.2.1).trans ?_
      rwa [map_zero2, bot_sup_eq]

theorem lifted_eval_rel_bound_of_trunc_le {Γ : A.M.Sub (Fin e)} (hlg : FiniteRankModel.size2 (commutant_bound_of_pow_sub
    (ev u e) Γ) = FiniteRankModel.size2 (commutant_bound_of_pow_sub (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (hIndexJ : commutant_bound_of_pow_sub (trunc ℤ n e) Γ ≤ H) (hN : commutant_bound_of_pow_sub (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.placeImage ℓ (commutant_bound_of_pow_sub (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 (M := A.M) (H ⊓ productSub fun j : Fin n => U j)) ≤
      n * A.localMapDefect ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 H) := by
  have low : (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← lift_top2, ← top]
    exact hIdealNeZero n
  have pure := (A.pure2 ℓ (commutant_bound_of_pow_sub (ev u e) Γ)).1
  have mid : (A.placeImage ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) (A.placeImage ℓ
      (commutant_bound_of_pow_sub (ev u e) Γ)) ≤
      (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.placeImage ℓ H).map (ev u n) :=
    sup_le ((map_ev_le_of_trunc_le ℓ hu hIndexJ).trans_eq (sup_comm _ _))
      (((shift_le_shift_iff _ pure.1 base_pow_mem_closed).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.rel_mono_left mid 𝔫
  rw [MeasuredSystem.rel_sup_eq_right_of_le _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.rel_triangle _ _ 𝔫).trans (add_le_add (eval_rel_le_sectionMassDefect ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (eval_rel_bound_of_shift_stable ℓ hu mono top hIdealNeZero hN)

end AuxiliaryTheory.EvaluationDefects
