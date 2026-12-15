/- Reading edition
Shows that the multiplication-by-h matrix modulo a monic polynomial is diagonalized by the
Vandermonde matrix of its roots, so its determinant is ∏ h(ρσ), including over Witt
vectors with separable reduction.
-/

module
public import P.AbelianHeights.Q.QuotientNormAndWittFormulas
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

public section

namespace ArithmeticCore.AbelianHeights2

open Polynomial

private theorem vandermonde_mul_mulMatrix_eq_diag {R : Type*} [CommRing R] [Nontrivial R]
    {c : R[X]} {d : ℕ} (hc : c.Monic) (hd : c.natDegree = d) (hdNeZero4 : d ≠ 0) {ρ : Fin d → R}
    (hRoots17 : ∀ σ, c.eval (ρ σ) = 0) (h : R[X]) :
    Matrix.vandermonde ρ * quotientMulMatrix c d h =
      Matrix.diagonal (fun σ => h.eval (ρ σ)) * Matrix.vandermonde ρ := by
  ext σ j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hdNeZero4 (by simpa using hd.symm)
  have hlt : (X ^ (j : ℕ) * h %ₘ c).natDegree < d :=
    (natDegree_modByMonic_lt _ hc hc1).trans_eq hd
  have heval : (X ^ (j : ℕ) * h %ₘ c).eval (ρ σ) = ρ σ ^ (j : ℕ) * h.eval (ρ σ) := by
    have := aeval_modByMonic_eq_self_of_root (p := X ^ (j : ℕ) * h) (x := ρ σ)
      (by rw [coe_aeval_eq_eval]; exact hRoots17 σ)
    simpa [coe_aeval_eq_eval] using this
  rw [eval_eq_sum_range' hlt, Finset.sum_range] at heval
  simp only [Matrix.vandermonde_apply, quotientMulMatrix, remCoeffs, Matrix.of_apply]
  rw [mul_comm (h.eval _), ← heval]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem mulMatrix_det_eq_prod_eval_roots {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) {ρ : Fin d → R} (hRoots17 : ∀ σ, c.eval (ρ σ) = 0)
    (hinj : Function.Injective ρ) (h : R[X]) : resultantDet c d h = ∏ σ, h.eval (ρ σ) := by
  unfold resultantDet
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  have key := congrArg Matrix.det (vandermonde_mul_mulMatrix_eq_diag hc hd hpos.ne' hRoots17 h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm _ (Matrix.vandermonde ρ).det] at key
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) key

private theorem exists_injective_witt_roots (p : ℕ) [Fact p.Prime] (S : Type) [Field S]
    [CharP S p] [IsAlgClosed S] (d : ℕ) (c : (WittVector p S)[X]) (hc : c.Monic)
    (hd : c.natDegree = d)
    (hsep : (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable) :
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) := by
  classical
  set φ : WittVector p S →+* S := WittVector.constantCoeff
  set finalCost := c.map φ with hcb
  have hNatDegree : finalCost.natDegree = d := by rw [hcb, hc.natDegree_map, hd]
  have hcard : finalCost.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      hNatDegree]
  let e := finalCost.roots.toFinset.equivFinOfCardEq hcard
  let r : Fin d → S := fun σ => (e.symm σ : S)
  have hr : ∀ σ, finalCost.eval (r σ) = 0 := fun σ => by
    have hmem := (e.symm σ).2
    rw [Multiset.mem_toFinset, mem_roots (hc.map φ).ne_zero] at hmem
    exact hmem
  have hrProp : Function.Injective r := fun a b hab => e.symm.injective (Subtype.ext hab)
  have hlift : ∀ σ, ∃ a : WittVector p S, c.eval a = 0 ∧ φ a = r σ := by
    intro σ
    obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective p (r σ)
    have hRealization : φ (c.eval a₀) = finalCost.eval (r σ) := by
      rw [hcb, eval_map, ← ha₀, eval₂_at_apply]
    have hDerivative : φ ((derivative c).eval a₀) = (derivative finalCost).eval (r σ) := by
      rw [hcb, derivative_map, eval_map, ← ha₀, eval₂_at_apply]
    have hI : c.eval a₀ ∈ Ideal.span {(p : WittVector p S)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
      exact hRealization.trans (hr σ)
    have hunit : IsUnit ((derivative c).eval a₀) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change φ _ ≠ 0
      rw [hDerivative]
      have := hsep.aeval_derivative_ne_zero (x := r σ) (by rw [coe_aeval_eq_eval]; exact hr σ)
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {(p : WittVector p S)})
      c hc a₀ hI (hunit.map _)
    refine ⟨a, ha, ?_⟩
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact hsub.trans ha₀
  choose ρ hρ hTransformEq7 using hlift
  refine ⟨ρ, hρ, fun a b hab => hrProp ?_⟩
  have : φ (ρ a) = φ (ρ b) := hab
  rwa [hTransformEq7, hTransformEq7] at this

theorem witt_norm_eq_prod_eval_roots : WittHenselSplittingNorm := by
  intro p _ S _ _ _ d c hc hd hsep
  obtain ⟨ρ, hRoots17, hinj⟩ := exists_injective_witt_roots p S d c hc hd hsep
  exact ⟨ρ, hRoots17, hinj, mulMatrix_det_eq_prod_eval_roots hc hd hRoots17
    (fun a b hab => hinj (congrArg (fun x => x.coeff 0) hab))⟩

end ArithmeticCore.AbelianHeights2
