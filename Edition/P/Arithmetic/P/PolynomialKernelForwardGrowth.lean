/- Reading edition
Establishes that a forward growth step dominates twice the square of the input and uses
this estimate to derive the bounded polynomial kernel statement.
-/

module
public import P.Arithmetic.F.ForwardGrowthBoundStatements
public import P.Vojta.B.BoundedKernelVectorsFromMinors
public import P.Vojta.I.IntegerPolynomialBoundProperties
public import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Main7.SubstMap.BoundedKernelVectorOfQuotientHeight
open Fintype (card)

namespace boundedLinearSolution

theorem le_growth20 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

theorem le_growth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_growth20 hG _)

theorem mul_self_add_self_le_base_growth (a g : ℕ) : g * (g + g) ≤ baseGrowth a g := by
  unfold baseGrowth
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem mul_self_add_self_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have hGLeIterate : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (le_growth_iterate h.1 8 g)
  exact (mul_self_add_self_le_base_growth a g).trans ((h.1.2 g).trans (hGLeIterate.trans (h.2 g)))

end boundedLinearSolution

open boundedLinearSolution in
theorem bounded_polynomial_kernel_after_forward_step : BoundedPolynomialKernelAfterForwardStep := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA hAux
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hMapSpec, hDecomp⟩ := Size2.BoundedLinearSystemSolution.exists_nonsingular_minor_spanning_rows2 M
  have he := injective_of_det_ne_zero M hMapSpec
  obtain ⟨l₀, hl₀⟩ := exists_not_mem_range_of_kernel_nonzero M hMapSpec hAux
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    cramerVector e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have hMapDet : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = cramerVector e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [map_cramerVector]
    congr 1
    · funext k
      simp only [Function.comp_apply, hMapDet]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hMapDet]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_self_add_self_le_forward_growth hS g)
  have hDetBounded : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded2 g (N i j)) →
      Bounded2 (G' g) N.det := fun N hN =>
    PolynomialBoundProperties.polynomial_bound_mono (by simpa using hsize) (PolynomialBoundProperties.bounded_det N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hEkNe : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, cramerVector, Pi.add_apply, he.extend_apply, Pi.single_apply, hEkNe, ↓reduceIte, add_zero]
      refine hDetBounded _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, cramerVector, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact PolynomialBoundProperties.bounded_neg2 (hDetBounded _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact PolynomialBoundProperties.bounded_zero _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [cramerVector, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact hMapSpec
  · have h := sum_mul_cramerVector_eq_zero M he l₀ hDecomp m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
