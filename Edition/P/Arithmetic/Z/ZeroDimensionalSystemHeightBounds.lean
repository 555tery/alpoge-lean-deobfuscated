/- Reading edition
Uses polynomial substitution and growth estimates to bound coordinate heights for systems
without free coordinates and converts multiplicative height bounds into logarithmic ones.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent
import P.Vojta.B.BoundedPolynomialArithmeticLemmas
import P.Arithmetic.H.HeightInvarianceUnderConjugacy
import P.Arithmetic.L.LocalPolynomialAndRootHeightBounds

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open StatementData (ht)

namespace ZeroDimensionalHeightBound
variable {k γ ι : Type} [Field k]

theorem bounded_mono139 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 hg hP

theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem polynomial_bound_rename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g 0 P 0
  exact h hP f

theorem univariate_bound_of_option_polynomial {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) :
    UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g 0 0 0
  exact h R hR

theorem aeval_subst (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem eval_option_equiv_left (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ parameterHeight c := by
  unfold parameterHeight
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)
  linarith

theorem growth_dominates_linear {b : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have hPowBound8 : (b + n + 2) ^ 2 ≤ baseGrowth b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (hPowBound8.trans (hG.2 n)), hlt.trans_le (hPowBound8.trans (hG.2 n))⟩

theorem le_growth_iterate {b : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (growth_dominates_linear hG _).1

theorem coordinate_height_of_no_free_vars [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction b G) (hRoot5 : Lang2.ImplicitDerivativeHeightBound G)
    (growthLabelVertex : boundedAlgebraicRelation b G) {d g : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.Size2 g) (hst : isRegularAtPoint 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * parameterHeight c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < baseGrowth b g := by unfold baseGrowth; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := growthLabelVertex (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => bounded_mono139 (growth_dominates_linear hG g).1 (hsize.2.1 i))
    (bounded_mono139 hg (bounded_X _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [eval_option_equiv_left, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aeval_subst]; conv_lhs => rw [hunique f]
  have hbound := hRoot5 (G (G g)) k 𝓛.γ c (a l) _
      (univariate_bound_of_option_polynomial (polynomial_bound_rename hPb e))
    (by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [imported_bound_spec])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [parameterHeight] using hbound

end ZeroDimensionalHeightBound

open ZeroDimensionalHeightBound in
theorem zero_dimensional_height_bound : ZeroDimensionalHeightBound := by
  intro b G G' hGMono hRoot5 growthLabelVertex k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := hGMono.1
  set N := G (G (G g))
  have hH := one_le_height2 c
  have hHeightSum : ∑ l, ht (a l) ≤ d * (N * parameterHeight c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * parameterHeight c :=
          Finset.sum_le_sum fun l _ => coordinate_height_of_no_free_vars hG hRoot5 growthLabelVertex hd hsize hst hs l
      _ = d * (N * parameterHeight c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (growth_dominates_linear hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have hIterLe : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_growth_iterate hG 5 _
    exact h1.trans_le ((h4 ▸ hIterLe).trans (hGMono.2 g))
  have hCastLt : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < parameterHeight c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * parameterHeight c) + d * parameterHeight c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * parameterHeight c := by push_cast; ring
    _ < G' g * parameterHeight c := mul_lt_mul_of_pos_right hCastLt hpos

end ArithmeticCore.UniformExplicitBoundsForm

end

namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open StatementData (ht)

namespace HeightEstimates

theorem ht_le_of_mul_height_bound {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hlog : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have hHeightEq7 : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [hHeightEq7, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, hHeightEq7]
  exact div_le_div_of_nonneg_right hlog hw.le

end HeightEstimates

open HeightEstimates in
theorem charpoly_height_estimate : charpolyCoeffHeightComparison := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have hNatDegree : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have hdPos : 0 < d := hd ▸ finrank_pos
  have hCoeffEq : ∀ l : Fin d, lmulCharpolyCoeffs k d x₀ l = p.coeff l := fun l => rfl
  have hLogTwoLeOne : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (lmulCharpolyCoeffs k d x₀ l) with ha
    have hRoot5 : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, hNatDegree, Finset.sum_range_succ, ← hNatDegree, hmonic.coeff_natDegree,
          hNatDegree, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine log_height_sum_le Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v hWitness => ?_)
      · simpa only [pow_one] using max_abv_root_le_mul_prod v hdPos a x₀ hRoot5
      · simpa only [pow_one] using max_abv_root_le_prod_of_nonarch
            (isNonarchimedean v hWitness) a x₀ hRoot5
    have h := ht_le_of_mul_height_bound Finset.univ a x₀ (Nat.cast_pos.mpr hdPos) 1 hH
    have hinv : ∀ l, ht (a l) = ht (lmulCharpolyCoeffs k d x₀ l) := fun l => ht_map (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have hLogD : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hdPos)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have hSplits : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← hNatDegree, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have hMapUniv : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have hHtConst : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine ht_eq_of_minpoly_root (k := k) x₀ (r i)
          (is_root_minpoly_of_lmul_charpoly (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (lmulCharpolyCoeffs k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) hSplits
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, hMapUniv]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have hAevalMap : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (lmulCharpolyCoeffs k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine log_height_sum_le Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v hWitness => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := max_esymm_le_two_pow_mul_prod v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (max_abv_aeval_le v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v hWitness
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact nonarch_max_esymm_le_prod hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (max_abv_aeval_le_of_nonarch hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := ht_le_of_mul_height_bound Finset.univ r _ (by positivity) e hH
    rw [hAevalMap, ht_map] at h
    simp only [hHtConst, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have hLogLe : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
    have hHeightEq7 : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he hHeightEq7, mul_nonneg (mul_nonneg he hHeightEq7) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he hHeightEq7) (by linarith : (0 : ℝ) ≤ d)]

end ArithmeticCore.UniformExplicitBoundsForm

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem height_witness_bound_mono : TangentHeightMonotonicity2 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C hDetAux4 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C hDetAux4).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C hDetAux4).2 w fun a l => hw a (f l)

end ArithmeticCore.UniformExplicitBoundsForm
