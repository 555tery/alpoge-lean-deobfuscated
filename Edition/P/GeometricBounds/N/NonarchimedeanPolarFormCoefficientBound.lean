/- Reading edition
Combines a plane model, bounded Laurent series, inversion and denominator clearing to
bound the scaled constant coefficient of an integral polar form by one.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework

noncomputable section

open NumberField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
open Genus2 Genus2.LaurentFiltrations Approximation3

private theorem coeff_algebraMap_laurent {E : Type} [Field E] (e : E) (k : ℤ) :
    (algebraMap E E⸨X⸩ e).coeff k = if k = 0 then e else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    Algebra.algebraMap_self_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem finite_polar_bound_from_plane_model : FinitePolarBoundFromPlaneModel := by
  intro hIterRegular hValuationLe hInv hRegularBound F E _ _ _ _ g n m A χ v w ι μ η hg hm hData3 hWitness hdisc hLabelBound hint
  obtain ⟨hDiscStep, y, a, N, hClearBound, hyAux8, haCondition, hEvalFamily⟩ := hRegularBound F E g n m A χ w.1 ι μ η hdisc hLabelBound
  obtain ⟨Ψ, J, y₀, z₀, hPsiSpec11, hchain, hVal2, hNondeg⟩ := hIterRegular F E g A w.1 ι μ hg hData3 hDiscStep
  obtain ⟨B, O, hB, hBSubset, hnorm, hDerivative, hlog⟩ := hValuationLe E w
  obtain ⟨-, -, -, -, hNondegLeft3, hNondegRight, hint'⟩ := hNondeg
  have hyMem : y₀ ∈ B := (hB y₀).2 ⟨1, hNondegLeft3⟩
  have hNotMem : z₀ ∈ B := (hB z₀).2 ⟨1, hNondegRight⟩
  have hyperfilter_le_atTop2 : Algebra.adjoin E {y₀} ≤ B := Algebra.adjoin_le (by simpa using hyMem)
  have hAdjoinLe5 : Algebra.adjoin E {y₀, z₀} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hyMem
    · exact hNotMem)
  have hIotaMem : ∀ b : A, ι b ∈ B := by
    intro b
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι b) (Algebra.subset_adjoin ⟨b, rfl⟩)
    refine hnorm (ι b) ?_ ⟨c, hyperfilter_le_atTop2 hc, hc0, hAdjoinLe5 hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hyperfilter_le_atTop2).toRingHom (RingHom.id _) rfl hi
  have hadj : Algebra.adjoin E (Set.range ι) ≤ B := Algebra.adjoin_le (by
    rintro _ ⟨b, rfl⟩
    exact hIotaMem b)
  let S : Subring E :=
    { carrier := {b | w b ≤ 1}
      mul_mem' := fun {x z} hx hz => by
        show w (x * z) ≤ 1
        rw [map_mul]
        exact (mul_le_mul hx hz (by positivity) zero_le_one).trans_eq (one_mul 1)
      one_mem' := by simp
      add_mem' := fun {x z} hx hz => (w.add_le x z).trans (max_le hx hz)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have hfac : ∀ i, IsMonicPole (2 * g) (y - algebraMap E E⸨X⸩ (a i)) ∧ SupportedIn S (y - algebraMap E E⸨X⸩ (a i)) := by
    intro i
    refine ⟨⟨?_, fun k hk => ?_⟩, fun k => ?_⟩
    · have hk : (-((2 * g : ℕ) : ℤ)) ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, coeff_algebraMap_laurent,        hClearBound.1]
      simp only [hk, ite_false, sub_zero]
    · have hk' : k ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, coeff_algebraMap_laurent, hClearBound.2 k hk]
      simp only [hk', ite_false, sub_zero]
    · rw [HahnSeries.coeff_sub, coeff_algebraMap_laurent]
      refine S.sub_mem (hyAux8 k) ?_
      split_ifs
      · exact haCondition i
      · exact S.zero_mem
  set P := ∏ i, (y - algebraMap E E⸨X⸩ (a i)) with hP
  have hP0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ h => ?_
    have h1 := (hfac i).1.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  have hPInv : P⁻¹ ∈ B := by
    rw [hP, ← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem B fun i _ => (hB _).2 ⟨1, ?_⟩
    exact hInv E S (2 * g) _ (hfac i).1 (hfac i).2
  have hSpanEq11 : ∀ x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1)), x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, hPsiSpec11]
      exact hDerivative _ (hIotaMem _)
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact B.add_mem hx hz
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact B.mul_mem (hadj c.2) hx
  have hBControl : Ψ η * J ^ m ∈ B := by
    have h := hSpanEq11 _ (hEvalFamily Ψ hPsiSpec11)
    have heq : Ψ η * J ^ m = P⁻¹ ^ N * (P ^ N * Ψ η * J ^ m) := by
      rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hP0), one_mul]
    rw [heq]
    exact B.mul_mem (B.pow_mem hPInv N) h
  have hPsiMap : ∀ c : F, Ψ (algebraMap F F⸨X⸩ c) = HahnSeries.C (algebraMap F E c) := by
    intro c
    have h1 := hPsiSpec11 ⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩
    have h2 : (⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩ : A) = algebraMap F A c := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have hConstCoeff3 : ∀ (e : E) (k : ℤ), (HahnSeries.C e : E⸨X⸩).coeff k = if k = 0 then e else 0 := by
    intro e k
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have hOAux : ∀ c, algebraMap F F⸨X⸩ c ∈ O.comap Ψ ↔ v c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, hPsiMap, ← hWitness c]
    have hCB : (HahnSeries.C (algebraMap F E c) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E c), fun k => ?_⟩
      simp only [Set.mem_ofPred_eq, hConstCoeff3]
      split_ifs
      · exact le_rfl
      · simp
    rw [hBSubset _ hCB]
    constructor
    · intro h
      simpa [hConstCoeff3] using h 0
    · intro h k
      simp only [Set.mem_ofPred_eq, hConstCoeff3]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) hOAux
  have hPsiClosure : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro b hb
      show Ψ b ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show b = ((⟨b, hb⟩ : A) : F⸨X⸩) from rfl, hPsiSpec11]
      exact Subfield.subset_closure (hIotaMem _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have hMemO2 : Ψ q * J ∈ O := by
    have h := hlog (Ψ u) (hPsiClosure u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have hProdMem2 : Ψ η * J ^ m ∈ O := by
    by_cases hqZero6 : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [hqZero6, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have hvAux : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hqZero6)
      have hDivEq2 : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 hvAux)).2 hle
      rw [ValuationSubring.mem_comap] at hDivEq2
      have hAevalPsi : Ψ q ≠ 0 := (map_ne_zero Ψ).2 hqZero6
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem hDivEq2 (pow_mem hMemO2 m)
  have hW := (hBSubset _ hBControl).1 hProdMem2 0
  rw [(hVal2 m η hLabelBound.1).2] at hW
  exact hW

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
