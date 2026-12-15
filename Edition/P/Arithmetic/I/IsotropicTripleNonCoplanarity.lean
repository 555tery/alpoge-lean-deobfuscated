/- Reading edition
Proves that three pairwise non-proportional isotropic vectors in (ZMod p)³ for odd p never
lie in a common plane, using cross products and the proportionality of orthogonal
isotropic vectors.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Matrix

namespace IsotropicNotInSpan

variable {K : Type*} [Field K]

private theorem eq_smul_of_cross_eq_zero {u w : Fin 3 → K} (hw : w ≠ 0) (h : crossProduct u w = 0) :
    ∃ l : K, u = l • w := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply, Pi.zero_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons] at h0 h1 h2
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  refine ⟨u i / w i, funext fun j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
    rw [div_mul_eq_mul_div, eq_div_iff hi]
  all_goals first
    | linear_combination
    | linear_combination h0
    | linear_combination -h0
    | linear_combination h1
    | linear_combination -h1
    | linear_combination h2
    | linear_combination -h2

private theorem eq_smul_of_isotropic_orthogonal {x y : Fin 3 → K} (hx : x ≠ 0) (hxx : x ⬝ᵥ x = 0)
    (hYY : y ⬝ᵥ y = 0) (hxy : x ⬝ᵥ y = 0) : ∃ l : K, y = l • x := by
  by_cases hw : crossProduct x y = 0
  · exact eq_smul_of_cross_eq_zero hx (by rw [← cross_anticomm, hw, neg_zero])
  · have hDot : ∀ v : Fin 3 → K, v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := fun v => by
      simp [dotProduct, Fin.sum_univ_three]
    have hxy' : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hxy
    rw [hDot] at hxx hYY
    have hx' : crossProduct x (crossProduct x y) = 0 := by
      ext j
      fin_cases j <;>
        simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
          cons_val_one, cons_val_two, head_cons, tail_cons, Pi.zero_apply]
      · linear_combination x 0 * hxy' - y 0 * hxx
      · linear_combination x 1 * hxy' - y 1 * hxx
      · linear_combination x 2 * hxy' - y 2 * hxx
    have hy' : crossProduct y (crossProduct x y) = 0 := by
      ext j
      fin_cases j <;>
        simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
          cons_val_one, cons_val_two, head_cons, tail_cons, Pi.zero_apply]
      · linear_combination x 0 * hYY - y 0 * hxy'
      · linear_combination x 1 * hYY - y 1 * hxy'
      · linear_combination x 2 * hYY - y 2 * hxy'
    obtain ⟨α, hα⟩ := eq_smul_of_cross_eq_zero hw hx'
    obtain ⟨β, hβ⟩ := eq_smul_of_cross_eq_zero hw hy'
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hα)
    refine ⟨β / α, ?_⟩
    calc y = β • crossProduct x y := hβ
      _ = (β / α) • (α • crossProduct x y) := by rw [smul_smul, div_mul_cancel₀ _ hα0]
      _ = (β / α) • x := by rw [← hα]

end IsotropicNotInSpan

open IsotropicNotInSpan in
theorem isotropic_triple_not_coplanar : IsotropicNotInSpan := by
  intro p _ hp u₁ secondVolume u₃ h₁ h₂ h₃ h12 h13 h23 a b h
  have hu₁ : u₁ ≠ 0 := by
    rintro rfl
    exact h23 b (by simpa using h)
  have ha : a ≠ 0 := by
    rintro rfl
    exact h23 b (by simpa using h)
  have hb : b ≠ 0 := by
    rintro rfl
    exact h13 a (by simpa using h)
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hExp : u₃ ⬝ᵥ u₃ = 2 * a * b * (u₁ ⬝ᵥ secondVolume) := by
    rw [h]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h₁, h₂,
      dotProduct_comm secondVolume u₁]
    ring
  have hPairing : u₁ ⬝ᵥ secondVolume = 0 := by
    rw [h₃] at hExp
    simpa [htwo, ha, hb] using hExp.symm
  obtain ⟨l, hl⟩ := eq_smul_of_isotropic_orthogonal hu₁ h₁ h₂ hPairing
  exact h12 l hl

end ArithmeticCore.ExtendedVars.RationalPlaces
