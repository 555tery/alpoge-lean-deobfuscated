/- Reading edition
Develops weight and edge-polynomial lemmas and monomial comparison inequalities to show
that a polynomial is dominated by its monomials on a truncated sector cut off below by a
smaller power curve.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace SectorDomination

theorem eq_of_wt_eq_of_fst_eq {lam : ℚ} {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m') (h0 : m 0 = m' 0) :
    m = m' := by
  have h1 : (m 1 : ℚ) = m' 1 := by
    simp only [wt, h0] at h
    linarith
  have hFirst : m 1 = m' 1 := by exact_mod_cast h1
  ext i
  fin_cases i
  · exact h0
  · exact hFirst

theorem sliceEdge_coeff_of_mem {f : BinaryPolynomial2} {lam μ : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hw : wt lam m = μ) : (edgePolynomial f lam μ).coeff (m 0) = f.coeff m := by
  rw [edgePolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro b hb hSizeEq2
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    rw [Finset.mem_filter] at hb
    exfalso
    exact hSizeEq2 (eq_of_wt_eq_of_fst_eq (hb.2.trans hw.symm) h)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) h

theorem exists_support_of_slice_coeff {f : BinaryPolynomial2} {lam μ : ℚ} {n : ℕ}
    (h : (edgePolynomial f lam μ).coeff n ≠ 0) : ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = n := by
  rw [edgePolynomial, Polynomial.finsetSum_coeff] at h
  obtain ⟨m, hm, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hn
  rw [Polynomial.coeff_monomial] at hNonzero
  exact hNonzero (by simp [hn])

theorem exists_trailing_support {f : BinaryPolynomial2} {lam μ : ℚ} (h : IsMaxWeight f lam μ) :
    ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = (edgePolynomial f lam μ).natTrailingDegree ∧
      ∀ m' ∈ f.support, wt lam m' = μ → m 0 ≤ m' 0 := by
  obtain ⟨m₀, hm₀, hw₀⟩ := h.2
  have hE : edgePolynomial f lam μ ≠ 0 := by
    intro hE
    have h0 := sliceEdge_coeff_of_mem hm₀ hw₀
    rw [hE, Polynomial.coeff_zero] at h0
    exact (mem_support_iff.1 hm₀) h0.symm
  have hc : (edgePolynomial f lam μ).coeff (edgePolynomial f lam μ).natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hE
  obtain ⟨m, hm, hw, ht⟩ := exists_support_of_slice_coeff hc
  refine ⟨m, hm, hw, ht, fun m' hm' hw' => ?_⟩
  rw [ht]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [sliceEdge_coeff_of_mem hm' hw']
  exact mem_support_iff.1 hm'

theorem ev_cast_sum (f : BinaryPolynomial2) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) =
      ∑ m ∈ f.support, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := by
  rw [ev, eval_eq']
  push_cast
  simp [Fin.prod_univ_two]

theorem monomial_le_mul_of_small_coordinate {u v κ : ℝ} {lam : ℚ} {i j t s : ℕ} (hu : 0 < u) (hWitness : 1 ≤ v) (hKappaPos : 0 ≤ κ)
    (hKappaLe : κ ≤ 1) (hULower6 : u ≤ κ * v ^ (lam : ℝ)) (CanMatch : t < i)
    (hw : (i : ℚ) * lam + j ≤ t * lam + s) : u ^ i * v ^ j ≤ κ * (u ^ t * v ^ s) := by
  have hNz2 : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = t + (n + 1) := ⟨i - t - 1, by omega⟩
  have h1 : u ^ (n + 1) ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le hULower6 _
  have h2 : κ ^ (n + 1) ≤ κ := pow_le_of_le_one hKappaPos hKappaLe (by omega)
  have h3 : (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j ≤ v ^ s := by
    rw [← Real.rpow_mul_natCast hNz2.le, ← Real.rpow_natCast v j, ← Real.rpow_add hNz2,
      ← Real.rpow_natCast v s]
    apply Real.rpow_le_rpow_of_exponent_le hWitness
    have h4 : lam * ((n + 1 : ℕ) : ℚ) + j ≤ s := by
      push_cast at hw ⊢
      linarith
    exact_mod_cast h4
  have hvAux4 : 0 ≤ v ^ j := pow_nonneg hNz2.le _
  have hEvalEq : 0 ≤ (v ^ (lam : ℝ)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg hNz2.le _) _
  have h5 : u ^ (n + 1) * v ^ j ≤ κ * v ^ s :=
    calc u ^ (n + 1) * v ^ j ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j :=
          mul_le_mul_of_nonneg_right h1 hvAux4
      _ = κ ^ (n + 1) * ((v ^ (lam : ℝ)) ^ (n + 1) * v ^ j) := by ring
      _ ≤ κ ^ (n + 1) * v ^ s := mul_le_mul_of_nonneg_left h3 (pow_nonneg hKappaPos _)
      _ ≤ κ * v ^ s := mul_le_mul_of_nonneg_right h2 (pow_nonneg hNz2.le _)
  calc u ^ (t + (n + 1)) * v ^ j = u ^ t * (u ^ (n + 1) * v ^ j) := by ring
    _ ≤ u ^ t * (κ * v ^ s) := mul_le_mul_of_nonneg_left h5 (pow_nonneg hu.le _)
    _ = κ * (u ^ t * v ^ s) := by ring

theorem monomial_lower_y_le {u v δ : ℝ} {t j s : ℕ} (hu : 0 ≤ u) (hWitness : 1 ≤ v) (hδ : 0 ≤ δ)
    (hValOne : 1 ≤ δ * v) (hjs : j < s) : u ^ t * v ^ j ≤ δ * (u ^ t * v ^ s) := by
  have hvAux4 : 0 ≤ v ^ j := pow_nonneg (by linarith) _
  have h1 : v ^ j ≤ δ * v ^ s :=
    calc v ^ j ≤ (δ * v) * v ^ j := le_mul_of_one_le_left hvAux4 hValOne
      _ = δ * v ^ (j + 1) := by ring
      _ ≤ δ * v ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hWitness hjs) hδ
  calc u ^ t * v ^ j ≤ u ^ t * (δ * v ^ s) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
    _ = δ * (u ^ t * v ^ s) := by ring

theorem monomial_le_of_power_dominance {u v A : ℝ} {alpha2 : ℚ} {i j t s : ℕ} (hu : 0 < u) (hWitness : 1 ≤ v) (hA : 1 ≤ A)
    (hUAux : A * v ^ (alpha2 : ℝ) ≤ u) (CanMatch : i < t) (hj : (j : ℚ) ≤ s + alpha2 * (t - i)) :
    A * (u ^ i * v ^ j) ≤ u ^ t * v ^ s := by
  have hNz2 : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = i + (n + 1) := ⟨t - i - 1, by omega⟩
  have hw : 0 ≤ v ^ (alpha2 : ℝ) := Real.rpow_nonneg hNz2.le _
  have h1 : A * (v ^ (alpha2 : ℝ)) ^ (n + 1) ≤ u ^ (n + 1) :=
    calc A * (v ^ (alpha2 : ℝ)) ^ (n + 1) ≤ A ^ (n + 1) * (v ^ (alpha2 : ℝ)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (pow_nonneg hw _)
      _ = (A * v ^ (alpha2 : ℝ)) ^ (n + 1) := by ring
      _ ≤ u ^ (n + 1) := pow_le_pow_left₀ (mul_nonneg (by linarith) hw) hUAux _
  have h2 : v ^ j ≤ v ^ s * (v ^ (alpha2 : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast hNz2.le, ← Real.rpow_natCast v j, ← Real.rpow_natCast v s,
      ← Real.rpow_add hNz2]
    apply Real.rpow_le_rpow_of_exponent_le hWitness
    have h3 : (j : ℚ) ≤ s + alpha2 * ((n + 1 : ℕ) : ℚ) := by
      push_cast at hj ⊢
      linarith
    exact_mod_cast h3
  have hui : 0 ≤ u ^ i := pow_nonneg hu.le _
  have hvs : 0 ≤ v ^ s := pow_nonneg hNz2.le _
  calc A * (u ^ i * v ^ j) ≤ A * (u ^ i * (v ^ s * (v ^ (alpha2 : ℝ)) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hui) (by linarith)
    _ = u ^ i * v ^ s * (A * (v ^ (alpha2 : ℝ)) ^ (n + 1)) := by ring
    _ ≤ u ^ i * v ^ s * u ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hui hvs)
    _ = u ^ (i + (n + 1)) * v ^ s := by ring

def sectorRegion (lam alpha2 : ℚ) (κ A c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ) ∧
    A * (z.2 : ℝ) ^ (alpha2 : ℝ) ≤ z.1}

theorem dominant_on_truncated_sector {f : BinaryPolynomial2} {lam alpha2 : ℚ} {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (htop : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀)
    (hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + alpha2 * (m₀ 0 - m 0)) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∀ A c : ℝ, C ≤ A → C ≤ c → IsMonomialDominant f (sectorRegion lam alpha2 κ A c) := by
  have hc₀ : f.coeff m₀ ≠ 0 := mem_support_iff.1 hm₀
  set a : ℝ := |(f.coeff m₀ : ℝ)| with haDef
  have ha : 0 < a := abs_pos.2 (by exact_mod_cast hc₀)
  set M : ℝ := ∑ m ∈ f.support, |(f.coeff m : ℝ)| with hMDef4
  have haM : a ≤ M :=
    Finset.single_le_sum (f := fun m => |(f.coeff m : ℝ)|) (fun m _ => abs_nonneg _) hm₀
  have hM : 0 < M := ha.trans_le haM
  set δ : ℝ := a / (2 * M) with hDelta2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hDelta2, div_le_one (by positivity)]
    linarith
  have hDeltaProp : δ * M = a / 2 := by
    rw [hDelta2]
    field_simp
  refine ⟨δ, δ⁻¹, hδ, (one_le_inv₀ hδ).2 hδ1, fun A c hA hc => ?_⟩
  refine ⟨|f.coeff m₀| / 2, by positivity, fun z hz m hm => ?_⟩
  obtain ⟨hLt, hzAux15, hInput5, hAnalyticAux⟩ := hz
  have hOneLe2 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hv1 : 1 ≤ (z.2 : ℝ) := by linarith
  have hNz2 : 0 < (z.2 : ℝ) := by linarith
  have hu : 0 < (z.1 : ℝ) := by exact_mod_cast hLt
  have hValOne : 1 ≤ δ * (z.2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans hInput5.le) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hDeltaAdjoin : 1 ≤ δ * A := by
    have h := mul_le_mul_of_nonneg_left hA hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hA1 : 1 ≤ A := hOneLe2.trans hA
  set P : ℝ := (z.1 : ℝ) ^ m₀ 0 * (z.2 : ℝ) ^ m₀ 1 with hPDef4
  have hMonomialAux : ∀ m : Fin 2 →₀ ℕ, 0 ≤ (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 :=
    fun m => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg hNz2.le _)
  have hP : 0 ≤ P := hMonomialAux m₀
  have hUpper : ∀ m ∈ f.support, m ≠ m₀ → (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ δ * P := by
    intro m hm hNonzero
    have hw := htop m hm
    simp only [wt] at hw
    have hmono := hMonomialAux m
    rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
    · have h1 := monomial_le_of_power_dominance hu hv1 hA1 hAnalyticAux h (hleft m hm h)
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1
          ≤ (δ * A) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := le_mul_of_one_le_left hmono hDeltaAdjoin
        _ = δ * (A * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)) := by ring
        _ ≤ δ * P := mul_le_mul_of_nonneg_left h1 hδ.le
    · have h1 : (m 1 : ℚ) ≤ m₀ 1 := by
        rw [h] at hw
        linarith
      have hFirst : m 1 ≤ m₀ 1 := by exact_mod_cast h1
      have h2 : m 1 < m₀ 1 := by
        refine lt_of_le_of_ne hFirst fun h3 => hNonzero ?_
        ext i
        fin_cases i
        · exact h
        · exact h3
      rw [h]
      exact monomial_lower_y_le hu.le hv1 hδ.le hValOne h2
    · exact monomial_le_mul_of_small_coordinate hu hv1 hδ.le hδ1 hzAux15 h hw
  have imported_bound_spec : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ P := by
    intro m hm
    by_cases hNonzero : m = m₀
    · rw [hNonzero]
    · exact (hUpper m hm hNonzero).trans (mul_le_of_le_one_left hP hδ1)
  set R : ℝ := ∑ m ∈ f.support.erase m₀, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)
    with hRDef2
  have hR : |R| ≤ δ * M * P := by
    calc |R| ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)| * (δ * P) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hNonzero, hm'⟩ := Finset.mem_erase.1 hm
          rw [abs_mul, abs_of_nonneg (hMonomialAux m)]
          exact mul_le_mul_of_nonneg_left (hUpper m hm' hNonzero) (abs_nonneg _)
      _ = (∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)|) * (δ * P) := by rw [Finset.sum_mul]
      _ ≤ M * (δ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ = δ * M * P := by ring
  have hF : ((ev f z : ℚ) : ℝ) = (f.coeff m₀ : ℝ) * P + R := by
    rw [ev_cast_sum, ← Finset.add_sum_erase _ _ hm₀]
  have hLow4 : a / 2 * P ≤ |((ev f z : ℚ) : ℝ)| := by
    have h1 := abs_add_le ((f.coeff m₀ : ℝ) * P + R) (-R)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hP] at h1
    rw [hF]
    have h2 : a * P - δ * M * P = a / 2 * P := by rw [hDeltaProp]; ring
    linarith
  have key :
      |(f.coeff m₀ : ℝ)| / 2 * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| := by
    rw [abs_of_pos hu, abs_of_pos hNz2]
    calc |(f.coeff m₀ : ℝ)| / 2 * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) ≤ a / 2 * P :=
          mul_le_mul_of_nonneg_left (imported_bound_spec m hm) (by positivity)
      _ ≤ |((ev f z : ℚ) : ℝ)| := hLow4
  exact_mod_cast key

end SectorDomination

end ArithmeticCore.Deduction2.BinaryValues2
