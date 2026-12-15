/- Reading edition
Proves that a regular system with no free directions has coordinates of height bounded by
a triple growth iterate times the parameter height, using growth-function monotonicity
lemmas.
-/

import P.Arithmetic.T.TangentSystemHeightIteration
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open StatementData (ht)

namespace ZeroDimensionalHeightBound
variable {k γ ι : Type} [Field k]

theorem bounded_mono139 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 hg hP

theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem polynomial_bound_rename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g 0 P 0
  exact h hP f

theorem univariate_bound_of_option_polynomial {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R) :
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
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height2 c := by
  unfold height2
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)
  linarith

theorem growth_dominates_linear {b : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have hSqLe : (b + n + 2) ^ 2 ≤ baseGrowth b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (hSqLe.trans (hG.2 n)), hlt.trans_le (hSqLe.trans (hG.2 n))⟩

theorem le_growth_iterate {b : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (growth_dominates_linear hG _).1

theorem coordinate_height_of_no_free_vars [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction b G) (hEvalZero41 : Lang2.ImplicitDerivativeHeightBound G)
    (growthLabelVertex : boundedAlgebraicRelation b G) {d g : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.Size2 g) (hst : isRegularAtPoint 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height2 c := by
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
  have hbound := hEvalZero41 (G (G g)) k 𝓛.γ c (a l) _ (univariate_bound_of_option_polynomial (polynomial_bound_rename hPb e))
    (by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [imported_bound_spec])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height2] using hbound

end ZeroDimensionalHeightBound

open ZeroDimensionalHeightBound in
theorem zero_dimensional_height_bound : ZeroDimensionalHeightBound := by
  intro b G G' hGMono hEvalZero41 growthLabelVertex k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := hGMono.1
  set N := G (G (G g))
  have hH := one_le_height2 c
  have hHeightSum : ∑ l, ht (a l) ≤ d * (N * height2 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height2 c :=
          Finset.sum_le_sum fun l _ => coordinate_height_of_no_free_vars hG hEvalZero41 growthLabelVertex hd hsize hst hs l
      _ = d * (N * height2 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (growth_dominates_linear hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have hIterLe : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_growth_iterate hG 5 _
    exact h1.trans_le ((h4 ▸ hIterLe).trans (hGMono.2 g))
  have hCastLt : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height2 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height2 c) + d * height2 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height2 c := by push_cast; ring
    _ < G' g * height2 c := mul_lt_mul_of_pos_right hCastLt hpos

end ArithmeticCore.UniformExplicitBoundsForm
