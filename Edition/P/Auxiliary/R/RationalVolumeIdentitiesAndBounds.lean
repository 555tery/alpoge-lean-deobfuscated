/- Reading edition
Derives rational volume formulas for scaling, composition, direct sums and changes of
coordinates, then bounds volumes using matrix entries and coprime shift parameters.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
import P.Auxiliary.I.IntegerMatrixVolumeAndSparsityBounds
import P.Auxiliary.C.CoprimeShiftMatrixLeftInverse

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem sizeLogCost_nonneg (m : ℕ) : 0 ≤ sizeLogCost m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem sizeLogCost_mono : Monotone sizeLogCost := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [sizeLogCost] using sizeLogCost_nonneg n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
theorem denominatorProduct_pos {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < denominatorProduct t :=
    MatrixAndDegreeTheory.denominatorProduct_pos t
theorem intMatrixCast_clearDenominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    intMatrixCast ℚ (clearDenominators t) = (denominatorProduct t : ℚ) • t := MatrixAndDegreeTheory.intMatrixCast_clearDenominators t

namespace DegreeTheory
open ArithmeticModel MatrixAndDegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem deg_bot : d.deg (⊥ : A.M.Sub ι) = 0 := MatrixAndDegreeTheory.deg_bot d
theorem deg_top : d.deg (⊤ : A.M.Sub ι) = 0 := MatrixAndDegreeTheory.deg_top d
theorem deg_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) : d.deg (LocalModels.productSub U) = ∑ j, d.deg (U j) :=
  MatrixAndDegreeTheory.deg_sigmaTensor d h
theorem deg_stack {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Generated (S j)) :
    d.deg (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := MatrixAndDegreeTheory.deg_stack d J S h

theorem rationalVolume_of_clear_denominator (hS : A.Generated S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : intMatrixCast ℚ t' = (q : ℚ) • t) :
    d.rationalVolume S t = d.volume3 S t' - FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (denominatorProduct t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (denominatorProduct_pos t).ne'
  have common : (denominatorProduct t : ℤ) • t' = q • clearDenominators t := intMatrixCast_injective <| by
    rw [intMatrixCast_smul, intMatrixCast_smul, h, intMatrixCast_clearDenominators, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := height_smul_origin_fixed d hS hd t'
  rw [common, height_smul_origin_fixed d hS hq, int_image_eq_map_of_smul (Int.cast_ne_zero.2 hq) h,
    int_image_eq_map_of_smul (Nat.cast_ne_zero.2 (denominatorProduct_pos t).ne') (intMatrixCast_clearDenominators t),
        Int.cast_natCast, Nat.abs_cast] at h₁
  rw [rationalVolume]
  linarith
theorem rationalVolume_intMatrixCast (hS : A.Generated S) (t : Matrix κ ι ℤ) : d.rationalVolume S (intMatrixCast ℚ t) =
    d.volume3 S t := by
  simpa using d.rationalVolume_of_clear_denominator hS (t := intMatrixCast ℚ t) (t' := t) one_ne_zero (by simp)
theorem rationalVolume_smul (hS : A.Generated S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rationalVolume S (q • t) = d.rationalVolume S t + FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := exists_int_matrix_multiple t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : intMatrixCast ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [intMatrixCast_smul, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have hLogBound28 : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.rationalVolume_of_clear_denominator hS (mul_ne_zero ha hd) hu', d.rationalVolume_of_clear_denominator hS ha hu,
      height_smul_origin_fixed d hS hn,
    SubmoduleModel.Sub.map_smul_of_isUnit hq.isUnit, int_image_eq_map_of_smul (Int.cast_ne_zero.2 ha) hu,
        hLogBound28, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem rationalVolume_one [DecidableEq ι] (hS : A.Generated S) : d.rationalVolume S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← intMatrixCast_one, d.rationalVolume_intMatrixCast hS, volume_eq_add_of_split d (one_mul 1),
      ArithmeticModel.commutant_bound_of_pow_sub, intMatrixCast_one, SubmoduleModel.Sub.map_one2, sub_self]
theorem rationalVolume_eq_zero_of_map_bot (hS : A.Generated S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) =
    ⊥) : d.rationalVolume S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := exists_int_matrix_multiple t
  rw [d.rationalVolume_of_clear_denominator hS hq hu, volume_zero_of_image_bot d ((int_image_eq_map_of_smul
      (Int.cast_ne_zero.2 hq) hu S).trans h), h, FiniteRankModel.dim_bot, zero_mul,
    sub_zero]
theorem rationalVolume_congr_on (hS : A.Generated S) {t t' : Matrix κ ι ℚ} (h : S ≤ SubmoduleModel.Sub.comap2 (t - t') ⊥) :
    d.rationalVolume S t = d.rationalVolume S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_int_matrix_multiple t t'
  have h' : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ u - intMatrixCast ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.rationalVolume_of_clear_denominator hS hq hu, d.rationalVolume_of_clear_denominator hS hq hu',
      volume_eval_scale d h', map_eq_of_le_ker_sub h]
theorem rationalVolume_blockDiagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS :
    A.Generated S) (hS' : A.Generated S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rationalVolume (blockSum2 S S') (Matrix.fromBlocks t 0 0 t') = d.rationalVolume S t + d.rationalVolume S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_int_matrix_multiple t t'
  have h : intMatrixCast ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [intMatrixCast_block_diag, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.rationalVolume_of_clear_denominator (generated_direct_sum hS hS') hq h,
      d.rationalVolume_of_clear_denominator hS hq hu, d.rationalVolume_of_clear_denominator hS' hq hu',
      volume_block_diagonal d hS hS',
    SubmoduleModel.Sub.map_blockSum_fromBlocks, FiniteRankModel.dim_sum]
  ring
theorem rationalVolume_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Generated S)
    (t : Matrix κ ι ℚ) : d.rationalVolume (perm_matrix e S) (t.submatrix f.symm e.symm) = d.rationalVolume S t := by
  obtain ⟨q, u, hq, hu⟩ := exists_int_matrix_multiple t
  have h : intMatrixCast ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.rationalVolume_of_clear_denominator (generated_map _ hS) hq h, d.rationalVolume_of_clear_denominator hS hq hu,
      volume_reindex d e f hS, map_reindex_submatrix, dim_perm_matrix]
theorem rationalVolume_renaming (g : finiteRenamingGroup CoordSlot) (hS : A.Generated S) (t : Matrix κ ι ℚ) :
    d.rationalVolume ((A.act.hom g).app ι S) t = d.rationalVolume S t := by
  rw [rationalVolume, rationalVolume, volume_renaming_invariant d g hS, ← (A.act.hom g).mapComm, A.hActDim]
theorem rationalVolume_mul_of_surjective [DecidableEq κ] (hS : A.Generated S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.rationalVolume S (p * t) = d.rationalVolume S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hWitness⟩ := exists_common_int_matrix_multiple t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : intMatrixCast ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [intMatrixCast_mul, hu, hWitness, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hDetCast : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← intMatrixCast, hWitness, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hDetCast ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hDetCast
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SubmoduleModel.Sub.map_map2, ht]
    exact SubmoduleModel.Sub.map_top_of_rightInverse (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.rationalVolume_of_clear_denominator hS (mul_ne_zero hq hq) h, d.rationalVolume_of_clear_denominator hS hq hu,
    volume_mul_of_image_top d hS ((int_image_eq_map_of_smul (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop,
        ht, FiniteRankModel.dim_top, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem rationalVolume_mul_add_kernel (hS : A.Generated S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rationalVolume S (s * t) + d.rationalVolume (S ⊓ SubmoduleModel.Sub.comap2 (s * t) ⊥) t =
        d.rationalVolume S t + d.rationalVolume (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, hWitness⟩ := exists_common_int_matrix_multiple t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : intMatrixCast ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [intMatrixCast_mul, hu, hWitness, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := volume_mul_add_volume_kernel d hS v u
  rw [int_kernel_eq_inf_ker_of_smul (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, int_image_eq_map_of_smul hq' hu] at hmul
  have hlg := FiniteRankModel.dim_eq_map_add_ker s (S.map t : A.M.Sub κ)
  rw [← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_map2] at hlg
  rw [d.rationalVolume_of_clear_denominator hS (mul_ne_zero hq hq) h, d.rationalVolume_of_clear_denominator hS hq hu,
      d.rationalVolume_of_clear_denominator (generated_map t hS) hq hWitness,
    d.rationalVolume_of_clear_denominator (generated_inf hS (generated_comap _ generated_bot)) hq hu,
        SubmoduleModel.Sub.map_map2, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem rationalVolume_fromCols_of_map_le [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rationalVolume (blockSum2 S S') (Matrix.fromCols t t') = d.rationalVolume S t -
      d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_int_matrix_multiple t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := generated_direct_sum hS hS'
  have hcols : intMatrixCast ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [intMatrixCast_fromCols, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.rationalVolume_of_clear_denominator hX hq hcols, d.rationalVolume_of_clear_denominator hS hq hu,
      volume_fromCols_eq_sub_kernel d hS hS' (by rwa [int_image_eq_map_of_smul hq' hu, int_image_eq_map_of_smul hq' hu']),
    int_kernel_eq_inf_ker_of_smul hq' hcols, SubmoduleModel.Sub.map_blockSum_fromCols, sup_eq_left.2 h,
        ← intMatrixCast_zero, ← intMatrixCast_one, ← intMatrixCast_fromCols,
    d.rationalVolume_intMatrixCast (generated_inf hX (generated_comap _ generated_bot))]
  ring

theorem rationalVolume_le_of_entriesBoundedBy (hS : A.Generated S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : entriesBoundedBy t N) :
    d.rationalVolume S t ≤ FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log N + 2 * sizeLogCost (Fintype.card ι +
        Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := exists_int_matrix_multiple t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ matrixHeight u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : matrixHeight u = 0
  · have huZero : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← int_image_eq_map_of_smul hq' hu, huZero, ArithmeticModel.commutant_bound_of_pow_sub, intMatrixCast_zero,
          SubmoduleModel.Sub.map_zero2]
    rw [d.rationalVolume_eq_zero_of_map_bot hS hbot, hbot, FiniteRankModel.dim_bot, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (sizeLogCost_nonneg _)
  have hAbsQPos : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (matrixHeight u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) hAbsQPos.le
  have hLogBound28 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul hAbsQPos.ne' hN.ne'] at hLogBound28
  have hK := volume_le_image_dim_log_add_cost d hS h₀ entry
  rw [int_image_eq_map_of_smul hq' hu] at hK
  have := mul_le_mul_of_nonneg_left hLogBound28 (FiniteRankModel.dim_nonneg (M := A.M) (S.map t))
  rw [d.rationalVolume_of_clear_denominator hS hq hu]
  linarith
theorem sup_left (hS : A.Generated S) (hS' : A.Generated S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [joinDefect_eq_localDefect]
  exact MatrixAndDegreeTheory.sup_left d hS hS'
private theorem rationalVolume_lower_of_scaled_inverse [DecidableEq ι] (hS : A.Generated S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : entriesBoundedBy t (|(c : ℝ)| ^ e)) :
    FiniteRankModel.size2 S * Real.log |(c : ℝ)| - 2 * sizeLogCost (Fintype.card κ + Fintype.card ι) ≤ d.rationalVolume S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.rationalVolume_mul_add_kernel hS t l
  rw [h, SubmoduleModel.Sub.comap_smul_of_isUnit hu, SubmoduleModel.Sub.comap_one, inf_bot_eq,
      d.rationalVolume_eq_zero_of_map_bot generated_bot (SubmoduleModel.Sub.map_bot2 l),
    d.rationalVolume_smul hS _ (pow_ne_zero _ hc), d.rationalVolume_one hS, SubmoduleModel.Sub.map_one2,
        Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.rationalVolume_le_of_entriesBoundedBy (generated_map l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [SubmoduleModel.Sub.map_map2, h, SubmoduleModel.Sub.map_smul_of_isUnit hu, SubmoduleModel.Sub.map_one2, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem abs_neg_pow_mul_pow_le {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem eventually_div_le_add {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    FiniteRankModel.size2 S * ht p - 2 * sizeLogCost (2 * e + 1) ≤ d.rationalVolume S (LocalModels.shiftMatrix (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [SubmoduleModel.Sub.eq_of_isEmpty S ⊥, d.rationalVolume_eq_zero_of_map_bot generated_bot
      (SubmoduleModel.Sub.map_bot2 _), FiniteRankModel.dim_bot, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (sizeLogCost_nonneg _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine rationalVolume_lower_of_scaled_inverse d hS (Int.cast_ne_zero.2 h₂)
        (LocalModels.alphaScaledLeftInverse_mul_shiftMatrix _ _ _) fun j m => ?_
    rw [LocalModels.alphaScaledLeftInverse]
    split_ifs with hjm
    · exact abs_neg_pow_mul_pow_le hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine rationalVolume_lower_of_scaled_inverse d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁))
        (LocalModels.betaScaledLeftInverse_mul_shiftMatrix _ _ _) fun j m => ?_
    rw [LocalModels.betaScaledLeftInverse]
    split_ifs with hjm
    · exact abs_neg_pow_mul_pow_le hle (by omega)
    · simp

end DegreeTheory
end AuxiliaryTheory
