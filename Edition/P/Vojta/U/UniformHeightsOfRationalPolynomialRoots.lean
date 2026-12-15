/- Reading edition
Uses finite and infinite place estimates for integral elements to bound the heights of
roots of a fixed nonzero rational polynomial uniformly over number fields.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.importedCharts.ThreePointLine
open NumberField Height Polynomial Module

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_one_of_is_integral7 {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem log_height_le_of_integral_infinite_bound2 {z : F} (hz : IsIntegral ℤ z) {B : ℝ} (hB : 1 ≤ B)
    (hWitness : ∀ v : InfinitePlace F, v z ≤ B) : logHeight₁ z ≤ finrank ℚ F * Real.log B := by
  have hBase4 : ∀ w : FinitePlace F, max (w z) 1 = 1 := fun w => max_eq_right (finite_place_le_one_of_is_integral7 hz w)
  have hfin : (∏ᶠ w : FinitePlace F, max (w z) 1) = 1 := by simp only [hBase4, finprod_one]
  have hSup4 : (∏ v : InfinitePlace F, max (v z) 1 ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact max_le (hWitness v) hB
  have hpos : 0 < ∏ v : InfinitePlace F, max (v z) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  show Real.log (mulHeight₁ z) ≤ _
  rw [NumberField.mulHeight₁_eq, hfin, mul_one, ← Real.log_pow]
  exact Real.log_le_log hpos hSup4

theorem exists_height_bound_of_polynomial_root {h : ℚ[X]} (hh : h ≠ 0) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x h = 0 → StatementData.ht x ≤ B := by
  classical
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h with hPEq9
  have hp : p ≠ 0 := by
    rw [hPEq9, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hh
  set a : ℤ := p.leadingCoeff with haDef
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set q : ℤ[X] := p.integralNormalization with hqDef
  have hq : q.Monic := monic_integralNormalization hp
  set quadraticFactor : ℂ[X] := q.map (algebraMap ℤ ℂ) with hMapEq30
  have hqCoeff : quadraticFactor ≠ 0 := (hq.map _).ne_zero
  refine ⟨Real.log (max |(a : ℝ)| 1) + Real.log (max (quadraticFactor.cauchyBound : ℝ) 1), ?_⟩
  intro F _ _ x hx
  have hxp : aeval x p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ h hx
  set y : F := algebraMap ℤ F a * x with hyDef
  have hBnd : aeval y q = 0 :=
    integralNormalization_aeval_eq_zero hxp (fun n hn => by simpa using hn)
  have hyIntegral : IsIntegral ℤ y := ⟨q, hq, by rwa [← aeval_def]⟩
  have hy : ∀ v : InfinitePlace F, v y ≤ max (quadraticFactor.cauchyBound : ℝ) 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    have he : eval (v.embedding y) quadraticFactor = v.embedding (aeval y q) := by
      rw [hMapEq30, eval_map, aeval_def, hom_eval₂,
        RingHom.ext_int (v.embedding.comp (algebraMap ℤ F)) (algebraMap ℤ ℂ)]
    have hRoot5 : quadraticFactor.IsRoot (v.embedding y) := by
      show eval _ quadraticFactor = 0
      rw [he, hBnd, map_zero]
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hqCoeff hRoot5
    have hlt' : ‖v.embedding y‖ < (quadraticFactor.cauchyBound : ℝ) := by exact_mod_cast hlt
    exact hlt'.le.trans (le_max_left _ _)
  have haIntegral : IsIntegral ℤ (algebraMap ℤ F a) := isIntegral_algebraMap
  have hav : ∀ v : InfinitePlace F, v (algebraMap ℤ F a) ≤ max |(a : ℝ)| 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    simp
  have ha' : algebraMap ℤ F a ≠ 0 := by simpa using ha
  have hXEq3 : x = (algebraMap ℤ F a)⁻¹ * y := by
    rw [hyDef, inv_mul_cancel_left₀ ha']
  have h1 := log_height_le_of_integral_infinite_bound2 hyIntegral (le_max_right _ _) hy
  have h2 := log_height_le_of_integral_infinite_bound2 haIntegral (le_max_right _ _) hav
  have h3 : logHeight₁ x ≤ logHeight₁ (algebraMap ℤ F a)⁻¹ + logHeight₁ y := by
    rw [hXEq3]
    exact logHeight₁_mul_le _ _
  rw [logHeight₁_inv] at h3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold StatementData.ht
  rw [div_le_iff₀ hd]
  calc logHeight₁ x ≤ _ := h3
    _ ≤ finrank ℚ F * Real.log (max |(a : ℝ)| 1) + finrank ℚ F * Real.log (max (quadraticFactor.cauchyBound : ℝ) 1) :=
        add_le_add h2 h1
    _ = _ := by ring

end ArithmeticCore.V.importedCharts.ThreePointLine
