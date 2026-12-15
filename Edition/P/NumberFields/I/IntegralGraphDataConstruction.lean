/- Reading edition
Combines bounded sheared pairs, power scaling, product relations and further arithmetic
hypotheses to construct integral graph data with the required evaluation and norm
properties.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData
import P.Arithmetic.L.LogHouseClosureProperties
import P.Arithmetic.S.SplitElementIntoPowerProducts

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

private theorem eval_rename_binary_variables {R : Type} [CommRing R] {r : ℕ} (z : witnessIndex r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : witnessIndex r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : witnessIndex r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem one_le_place_pow_mul_prod_pow {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem le_log_norm_of_le_log_places (hL : LogNormProperties) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ logNorm2 x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hLogNormEq : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [hLogNormEq] at key
  nlinarith

theorem integral_graph_data_of_components : ∀ (_ : NumberFieldConstantBounds) (_ : LogNormProperties) (_ : BoundedShearedPairExists) (_ : PowerScalingExists)
    (_ : BoundedPowerDecomposition) (_ : BoundedProductRelation) (_ : BoundedLinearCombination), IntegralGraphDataExists := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hAProp hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hLogX, hlBound, hnorm, hYBound, hMemRadical, hClosureAux⟩ :=
    hP F q G H a b hG hH hAProp hb hab hh
  set Y := eval ![x, y] (shearPolynomial j G) with hYDef
  obtain ⟨β, ζ, s₀, hZetaMul, hs₀, hSizeZeta, hBetaAux, hSplit⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hFacBound, hHeightYLower, hlu, hPsiSpec, hPsiAux, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have hPsiNeZero : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hProdNeZero : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hPsiNeZero
  have hOneLePlace : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    one_le_place_pow_mul_prod_pow x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hRhoSpec, hZetaSpec⟩ := hS F β ζ s₀ (x ^ K * ψ) hZetaMul hProdNeZero hOneLePlace
  obtain ⟨s', t', M, hBezout, hMBound, hLogMax, hlt', hOneLeKappa⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hHtLe : StatementData.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm2 x :=
    le_log_norm_of_le_log_places hL x hx0 _ fun w => (hw w).2
  have hlφ : logNorm2 (x ^ K * ψ) = K * logNorm2 x + logNorm2 ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) hPsiNeZero).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hLogHouseMul : logHouse (x ^ K * ψ) ≤ K * logHouse x + logHouse ψ := by
    linarith [(ArithmeticCore.F.log_house_properties2 F (x ^ K) ψ).1, ArithmeticCore.F.logHouse_pow_le2 ArithmeticCore.F.log_house_properties2 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      ySpec := hY
      ne := ⟨hs₀, hn₀, hMBound, hx0, hProdNeZero⟩
      coeff := hClosureAux
      const := ⟨hSizeZeta, hFacBound, hLogMax⟩
      value := hYBound
      point := ⟨hLogX, hlBound, hHtLe⟩
      unit := ⟨hBetaAux, hSplit⟩
      auxiliary_structure_of_components := ?_
      logHouseBound2 := ?_
      sizes := ⟨hRhoSpec, (by linarith : logHouse ρ' ≤ logHouse β + 3 * logApproximationFactor F), hHeightYLower, hOneLeKappa, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [auxiliaryPolynomialSystem, eval_rename_binary_variables, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hYDef]
    · rw [← hZetaMul]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hBezout
  · show K * logNorm2 x + ((1 - 2 / (r : ℝ)) * logNorm2 Y - binaryFormRadical q G a b - logApproximationFactor F) ≤
      logNorm2 (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show logHouse (x ^ K * ψ) ≤ K * logHouse x + logNorm2 Y + r ^ 4 * logApproximationFactor F
    linarith

end ArithmeticCore.NumberFields.CoordDual.Data2
