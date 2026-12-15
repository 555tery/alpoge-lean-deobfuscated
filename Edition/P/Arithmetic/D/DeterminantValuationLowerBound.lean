/- Reading edition
Bounds the normalized valuation of a nonzero determinant below by the sum of column bounds
minus the total nonnegative entrywise losses.
-/

module
public import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

private theorem ord_pos_of_over {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) :
    0 < ord2 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [ord2]
  omega

private theorem ord_le_of_valuation_le {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : ord2 w z ≤ ord2 w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [ord2, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem ord_mul3 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    ord2 w (y * z) = ord2 w y + ord2 w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [ord2, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem ord_prod {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : ord2 w (∏ i ∈ t, f i) = ∑ i ∈ t, ord2 w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ord2]
  | insert a t ha ih =>
    have hNonzeroOnT : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ord_mul3 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 hNonzeroOnT), ih hNonzeroOnT]

private theorem ord_int_unit_smul {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    ord2 w (u • y) = ord2 w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, ord2, Units.smul_def]

theorem det_order_bound : DetValuationLowerBoundWithLosses := by
  intro L _ _ w q s N β ℓ hw hℓ hN hBeta
  classical
  have hc : (0 : ℝ) < (ord2 w (q : L) : ℝ) := by exact_mod_cast ord_pos_of_over hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with htDef
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact hBeta ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have hPermProdNeZero : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [htDef, h])
    exact fun i => Finset.prod_ne_zero_iff.1 hPermProdNeZero i (Finset.mem_univ i)
  have hSumDecomp : ord2 w (t σ) = ∑ i, ord2 w (N (σ i) i) := by
    rw [htDef, ord_int_unit_smul, ord_prod _ _ fun i _ => hentry i]
  have h1 : normalizedValue2 w q (t σ) ≤ normalizedValue2 w q N.det := by
    have := ord_le_of_valuation_le hBeta ht hle
    unfold normalizedValue2
    gcongr
  have h2 : normalizedValue2 w q (t σ) = ∑ i, normalizedValue2 w q (N (σ i) i) := by
    simp only [normalizedValue2, hSumDecomp, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, normalizedValue2 w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
