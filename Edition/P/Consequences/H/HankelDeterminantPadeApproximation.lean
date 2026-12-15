/- Reading edition
Builds a Hankel matrix and linear functional from a coefficient sequence and shows that
vanishing Hankel determinants over a degree range give a Padé-type rational approximation
to a power series.
-/

module
public import P.Consequences.A.AsymptoticRestrictionStatements
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

open Polynomial

variable {k : Type} [Field k]

private def hankelFunctional (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem hankelFunctional_C_mul_X_pow (b : ℕ → k) (c : k) (n : ℕ) :
    hankelFunctional b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [hankelFunctional, mul_comm]

private theorem hankelFunctional_X_pow (b : ℕ → k) (n : ℕ) : hankelFunctional b (X ^ n) = b n := by
  simpa using hankelFunctional_C_mul_X_pow b 1 n

private def hankelMatrix (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def polyOfCoeffs3 {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem degree_polyOfCoeffs_lt {D : ℕ} (v : Fin D → k) : (polyOfCoeffs3 v).degree < D :=
  degree_sum_fin_lt v

private theorem coeff_polyOfCoeffs2 {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (polyOfCoeffs3 v).coeff i = v i := by
  classical
  simp only [polyOfCoeffs3, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem polyOfCoeffs_coeff_eq {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    polyOfCoeffs3 (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact coeff_polyOfCoeffs2 (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (degree_polyOfCoeffs_lt _) (by exact_mod_cast not_lt.mp hn))

private theorem hankel_mulVec_eq_functional (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (hankelMatrix b D).mulVec v j = hankelFunctional b (polyOfCoeffs3 v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, hankelMatrix, Matrix.of_apply, polyOfCoeffs3, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, hankelFunctional_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem exists_kernel_poly_of_det_eq_zero {b : ℕ → k} {D : ℕ} (h : (hankelMatrix b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, hankelFunctional b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨polyOfCoeffs3 w, fun h0 => hw0 ?_, degree_polyOfCoeffs_lt w, fun j hj => ?_⟩
  · funext i
    simpa [coeff_polyOfCoeffs2] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [hankel_mulVec_eq_functional] at this

private theorem eq_zero_of_det_ne_zero_of_orthogonal {b : ℕ → k} {m : ℕ} (h : (hankelMatrix b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, hankelFunctional b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← polyOfCoeffs_coeff_eq hr, h0]
    simp [polyOfCoeffs3]
  · funext j
    rw [hankel_mulVec_eq_functional, polyOfCoeffs_coeff_eq hr]
    exact hz j j.2

private theorem exists_monic_orthogonal_of_det_ne_zero {b : ℕ → k} {m : ℕ} (h : (hankelMatrix b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, hankelFunctional b (g * X ^ j) = 0 := by
  classical
  set H := hankelMatrix b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + polyOfCoeffs3 (H⁻¹.mulVec w), monic_X_pow_add (degree_polyOfCoeffs_lt _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_polyOfCoeffs_lt _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [hankel_mulVec_eq_functional] at this
    rw [add_mul, map_add, this, ← pow_add, hankelFunctional_X_pow]
    simp [w]

private theorem functional_eq_zero_of_vanish_on_powers (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem functional_eq_leadingCoeff_mul (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem orthogonal_extends_through_singular_range {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, hankelFunctional b (r * X ^ j) = 0) → r = 0)
    (hSingle4 : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, hankelFunctional b (v * X ^ j) = 0)
    (affine_height_le_projection_add_const : ∀ j < m, hankelFunctional b (g * X ^ j) = 0) : ∀ j < N,
        hankelFunctional b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have hNonzero : ∃ j, j < N ∧ hankelFunctional b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find hNonzero
  have hNotDvd : p < N := (Nat.find_spec hNonzero).1
  have hp : hankelFunctional b (g * X ^ p) ≠ 0 := (Nat.find_spec hNonzero).2
  have hbelow : ∀ n < p, hankelFunctional b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min hNonzero hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (affine_height_le_projection_add_const p (not_le.mp hlt))
  obtain ⟨v, hNz2, hValEq3, hWitness⟩ := hSingle4 (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (hankelFunctional b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = hankelFunctional b (g * h) := fun h => rfl
  have hPsiX : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have hvDegree : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hNz2).mpr (by exact_mod_cast hValEq3))
  have hvDiv : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := hWitness j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine functional_eq_zero_of_vanish_on_powers ψ _ fun n hn => hPsiX n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← hvDiv, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have hqPos2 : v /ₘ g ≠ 0 := by
    intro h0
    apply hNz2
    rw [← hvDiv, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have hdeg : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) hqPos2]
    omega
  have h1 := hWitness (p - s) (by omega)
  rw [← hvDiv, hr, zero_add, mul_assoc, ← hψ,
    functional_eq_leadingCoeff_mul ψ _ fun n hn => hPsiX n (hdeg ▸ hn), hdeg, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hqPos2) hp h1

private theorem functional_mul_X_pow_eq_sum (b : ℕ → k) (g : k[X]) (j : ℕ) :
    hankelFunctional b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, hankelFunctional_C_mul_X_pow]

private theorem coeff_reverse_mul_series_eq_functional (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      hankelFunctional b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, functional_mul_X_pow_eq_sum]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : g.natDegree + 1 ≤ g.natDegree + j + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 2 <;> omega
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le g)
      (by simpa using hi)), zero_mul]

theorem pade_approx_of_vanishing_hankel_dets : VanishingHankelPadeExistence := by
  intro k _ f D₀ D₁ hD hDetAux4
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (hankelMatrix b D).det ≠ 0) D₀
  have hm : (hankelMatrix b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (hankelMatrix b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have hMD : m ≤ D₀ := Nat.findGreatest_le D₀
  have hSingle4 : ∀ D, m < D → D ≤ D₁ → (hankelMatrix b D).det = 0 := fun D hD' hDBound => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact hDetAux4 D (by omega) hDBound
  obtain ⟨g, hg, hgm, affine_height_le_projection_add_const⟩ := exists_monic_orthogonal_of_det_ne_zero hm
  have imported_bound_spec := orthogonal_extends_through_singular_range hg hgm (fun r hr hz =>
      eq_zero_of_det_ne_zero_of_orthogonal hm hr hz)
    (fun D hD' hDBound => exists_kernel_poly_of_det_eq_zero (hSingle4 D hD' hDBound)) affine_height_le_projection_add_const
  set B := PowerSeries.mk b
  set Q := g.reverse
  have hDegBound2 : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have hAuxBound6 : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases hSizeNonneg2 : T = 0
    · exact Or.inr hSizeNonneg2
    · left
      exact (natDegree_lt_iff_degree_lt hSizeNonneg2).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at hAuxBound6 ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, hDegBound2.trans hMD, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hDegBound2.trans hMD)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [hAuxBound6]
      push_cast
      ring
    rw [key]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hnm
      · exact sub_self _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hnm)
        rw [← hgm, coeff_reverse_mul_series_eq_functional, imported_bound_spec j (by omega), sub_zero]

end ArithmeticResults.Curves2
