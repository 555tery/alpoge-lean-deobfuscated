/- Reading edition
Combines the infinite-place multiplicity sum identity, a summed height bound and the
finite-place excess estimate to establish the small-excess denominator reduction with an
explicit constant quadratic in the degree.
-/

module
public import P.Arithmetic.L.LatticeConvolutionArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
open ArithmeticCore.V.QuotientClosure NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

namespace SmallExcessDenominatorReduction

theorem sum_mult_infinitePlace_eq_finrank (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem sum_mult_mul_const_eq_finrank_mul (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, sum_mult_infinitePlace_eq_finrank]

theorem sum_height_le_card_mul {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end SmallExcessDenominatorReduction

open SmallExcessDenominatorReduction in
theorem small_excess_denominator_reduction_holds : SmallExcessDenominatorReduction := by
  intro additionLawsExistIff hIndependent2 ideal regularWhereMem d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨hLD, hGrowthAux3⟩ := additionLawsExistIff F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have hHNonneg : 0 ≤ H := by linarith
  have hDPos : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have hNBound : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with htDef
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [htDef, sum_mult_mul_const_eq_finrank_mul, hd]; field_simp
  obtain ⟨n, hnI, hnNonneg, hsize⟩ := hIndependent2 F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, hnNonneg, hden n hnI, ?_, ?_⟩
  ·
    have hAbsNormPos : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := sum_height_le_card_mul z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ hDPos]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have hLBound : 0 ≤ L := by positivity
    have hle : logHouse n ≤ L := by
      rw [(hGrowthAux3 n n).2.2.2.2.2.2.2.2.1 L hLBound]
      intro v
      have hWitness : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast hnNonneg
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [htDef] at h1
        have : 2 * (d : ℝ) * onePlusLogAbsDiscriminant F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log hWitness).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc logHouse n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := regularWhereMem F I n hnI hnNonneg {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have hLogHeight2 : integerLogHeight (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (hGrowthAux3 n n).2.2.2.2.2.2.2.1 hnNonneg
    have hNormBound21 : integerLogHeight (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * onePlusLogAbsDiscriminant F := by
      rw [hLogHeight2]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * onePlusLogAbsDiscriminant F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, sum_mult_mul_const_eq_finrank_mul, hd]
            ring
    have hFinite : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * onePlusLogAbsDiscriminant F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * onePlusLogAbsDiscriminant F := by
      have : (0 : ℝ) ≤ onePlusLogAbsDiscriminant F := by linarith
      positivity
    nlinarith

end ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
