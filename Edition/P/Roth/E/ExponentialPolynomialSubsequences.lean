/- Reading edition
Bounds heights of powers, products and sums of algebraic numbers. Rewrites an exponential
polynomial along an arithmetic progression of indices as a new exponential polynomial with
bounded-height coefficients and bases.
-/

module

public import P.Roth.S.SimpleRecurrencePositivitySpecs
import P.Roth.S.ScalarHeightArithmeticAndEmbeddings
import P.Roth.N.NormalizedNumberFieldLogHeights
import P.Roth.H.HeightIntegerPowerScaling
import P.Roth.S.ScalarHeightProductAndSumReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma height_pow2 (a : K) (i : ℕ) : scalarHeight (a ^ i) = i * scalarHeight a := by
  have h := height_zpow_of_logHeight_bridge normalized_log_height_identities K a (i : ℤ)
  rw [zpow_natCast] at h
  rw [h]
  simp

private lemma height_mul_pow_le {hβ hγ L r : ℕ} (b c : K) (hb : scalarHeight b ≤ hβ)
    (hc : scalarHeight c ≤ hγ) (hr : r ≤ L) :
    scalarHeight (c * b ^ r) ≤ (hγ : ℝ) + L * hβ := by
  have hmul := (scalar_height_bounds_of_identities normalized_log_height_identities K c (b ^ r)).1
  rw [height_pow2] at hmul
  have hHeightNonneg : 0 ≤ scalarHeight b := (scalar_height_basic_facts K).2.2.1 b
  have hrLeL : (r : ℝ) ≤ L := by exact_mod_cast hr
  have hPowBound8 : (r : ℝ) * scalarHeight b ≤ L * hβ :=
    calc (r : ℝ) * scalarHeight b ≤ L * scalarHeight b := mul_le_mul_of_nonneg_right hrLeL hHeightNonneg
      _ ≤ L * hβ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  linarith

private lemma height_sum_mul_pow_le {k L hβ hγ r : ℕ} (β γ : Fin k → K)
    (hBetaScaleLeH : ∀ j, scalarHeight (β j) ≤ hβ) (hGamma12 : ∀ j, scalarHeight (γ j) ≤ hγ) (hr : r ≤ L)
    (G : Finset (Fin k)) :
    scalarHeight (∑ j ∈ G, γ j * β j ^ r) ≤ k * ((hγ : ℝ) + L * hβ + 1) := by
  have hsum := (scalar_height_basic_facts K).1 (Fin k) G (fun j => γ j * β j ^ r)
  have hSumHeightBound : ∑ j ∈ G, scalarHeight (γ j * β j ^ r) ≤ G.card * ((hγ : ℝ) + L * hβ) := by
    have h := Finset.sum_le_sum (s := G)
      (fun j _ => height_mul_pow_le (β j) (γ j) (hBetaScaleLeH j) (hGamma12 j) hr)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (G.card : ℝ) ≤ k := by
    have h := Finset.card_le_univ G
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoLe : (G.card : ℝ) * Real.log 2 ≤ G.card * 1 :=
    mul_le_mul_of_nonneg_left hLogTwoLeOne (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ hγ + L * hβ + 1 := by positivity
  have hsplit : (G.card : ℝ) * ((hγ : ℝ) + L * hβ + 1) =
      G.card * ((hγ : ℝ) + L * hβ) + G.card * 1 := by ring
  calc scalarHeight (∑ j ∈ G, γ j * β j ^ r)
      ≤ G.card * ((hγ : ℝ) + L * hβ + 1) := by linarith
    _ ≤ k * ((hγ : ℝ) + L * hβ + 1) := mul_le_mul_of_nonneg_right hcard hnn

theorem exponential_polynomial_subsequence : NondegenerateSubsequenceSpec := by
  intro K _ _ k L hβ hγ β γ hinj hNe hL hTorsion hBetaScaleLeH hGamma12 r hr
  classical
  set V : Finset K := Finset.univ.image (fun j => β j ^ L)
  set grp : K → K := fun v =>
    ∑ j ∈ Finset.univ.filter (fun j => β j ^ L = v), γ j * β j ^ r with hFiberCard
  set W : Finset K := V.filter (fun v => grp v ≠ 0)
  have hExistsPow : ∀ w : W, ∃ j, β j ^ L = (w : K) := fun w => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 w.2).1
    exact ⟨j, hj⟩
  refine ⟨W.card, fun s => (W.equivFin.symm s : K), fun s => grp (W.equivFin.symm s),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · refine And.intro (fun s => ?_) (fun s t hst m hm hPowBound8 => ?_)
    · obtain ⟨j, hj⟩ := hExistsPow (W.equivFin.symm s)
      change (W.equivFin.symm s : K) ≠ 0
      rw [← hj]
      exact pow_ne_zero _ (hNe j)
    · obtain ⟨j, hj⟩ := hExistsPow (W.equivFin.symm s)
      obtain ⟨i, hi⟩ := hExistsPow (W.equivFin.symm t)
      apply hst
      have hRatioPow : (β j / β i) ^ L = 1 := by
        apply hTorsion
        refine ⟨L * m, Nat.mul_pos hL hm, ?_⟩
        rw [pow_mul, div_pow, hj, hi]
        exact hPowBound8
      have heq : β j ^ L = β i ^ L := by
        rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hNe i))] at hRatioPow
      apply W.equivFin.symm.injective
      apply Subtype.ext
      rw [← hj, ← hi, heq]
  · intro s
    exact (Finset.mem_filter.1 (W.equivFin.symm s).2).2
  · intro s
    obtain ⟨j, hj⟩ := hExistsPow (W.equivFin.symm s)
    simp only [← hj, height_pow2]
    exact mul_le_mul_of_nonneg_left (hBetaScaleLeH j) (Nat.cast_nonneg L)
  · intro s
    have h := height_sum_mul_pow_le β γ hBetaScaleLeH hGamma12 hr.le
      (Finset.univ.filter (fun j => β j ^ L = (W.equivFin.symm s : K)))
    push_cast
    exact h
  · intro m
    have hPowSplit : ∀ j, γ j * β j ^ (L * m + r) = (γ j * β j ^ r) * (β j ^ L) ^ m := by
      intro j
      rw [pow_add, ← pow_mul]
      ring
    simp_rw [hPowSplit]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun j => β j ^ L) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have hGroupSum : ∀ v ∈ V, ∑ i ∈ Finset.univ.filter (fun i => β i ^ L = v),
        γ i * β i ^ r * (β i ^ L) ^ m = grp v * v ^ m := by
      intro v _
      simp only [hFiberCard, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl hGroupSum,
      ← Finset.sum_filter_of_ne (p := fun v => grp v ≠ 0) (fun v _ h => left_ne_zero_of_mul h)]
    exact ((Equiv.sum_comp W.equivFin.symm (fun w : W => grp w * (w : K) ^ m)).trans
      (Finset.sum_coe_sort W (fun v => grp v * v ^ m))).symm

end ArithmeticCore.Roth2.Subspace2
