/- Reading edition
Represents points of the projective line by vectors, shows the wedge vanishes exactly on
equal points, relates GL2 action to matrix multiplication, and proves the action is triply
transitive.
-/

module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLine4

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_infty : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem rep_coe (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def wedge2 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem cross_rep_eq_zero_iff {s t : OnePoint K} : wedge2 (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [wedge2, sub_eq_zero]

theorem cross_smul_left (r : K) (x y : Fin 2 → K) : wedge2 (r • x) y = r * wedge2 x y := by
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]; ring

theorem cross_mulVec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    wedge2 (M *ᵥ x) (M *ᵥ y) = M.det * wedge2 x y := by
  simp [wedge2, det_fin_two]; ring

private theorem rep_ne_zero (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem mulVec_rep_ne_zero (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (rep_ne_zero c)

variable [DecidableEq K]

private theorem equivProjectivization_eq_mk_rep (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (rep_ne_zero c) := by
  cases c <;> rfl

private theorem equivProjectivization_smul_eq_mk (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (mulVec_rep_ne_zero γ c) := by
  rw [OnePoint.equivProjectivization_smul, equivProjectivization_eq_mk_rep, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem exists_mulVec_rep_eq_smul (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (equivProjectivization_smul_eq_mk γ c).symm.trans (equivProjectivization_eq_mk_rep (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => mulVec_rep_ne_zero γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem smul_eq_of_mulVec_rep {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [equivProjectivization_smul_eq_mk, equivProjectivization_eq_mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem exists_gl_map_infty_zero_one {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : wedge2 x y ≠ 0 := fun h => h₁ (cross_rep_eq_zero_iff.1 h)
  set a := wedge2 (rep u) y / wedge2 x y; set b := wedge2 x (rep u) / wedge2 x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * wedge2 x y by simp [M, det_fin_two, wedge2]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (cross_rep_eq_zero_iff.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (cross_rep_eq_zero_iff.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [wedge2] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, smul_eq_of_mulVec_rep (r := a) ?_,
    smul_eq_of_mulVec_rep (r := b) ?_, smul_eq_of_mulVec_rep (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem exists_gl_map_three_points {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := exists_gl_map_infty_zero_one h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := exists_gl_map_infty_zero_one h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLine4
