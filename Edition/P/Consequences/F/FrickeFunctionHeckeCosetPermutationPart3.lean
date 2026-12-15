/- Reading edition
Shows that multiplication by p permutes residues mod a different prime l, giving a coset
relabelling under which Fricke functions on Hecke translates become Fricke functions at
shifted arguments.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

private theorem mul_mod_prime_injective {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 hLogHeight2
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem frickeFunction_heckeAction_perm (hW : frickeInvariance) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      frickeFunction k p (((heckeMatrix l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (heckeAction l (some b) τ) =
        frickeFunction k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (mul_mod_prime_injective hp hl hLogHeight2)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have hfEq : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have hDivEq2 : p * (j : ℕ) = l * m + b := by rw [← hfEq]; exact (Nat.div_add_mod _ _).symm
  have hAux : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) hDivEq2
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have hLowerBound : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have hMapAux4 : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos hLowerBound
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [heckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at hAux
      linear_combination (-a 1) * hAux
    · simp [heckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have hImAux : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos hLowerBound
    have hDivEqComplex : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast hDivEq2
    have hCastLNeZero : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, heckeAction]
    simp only [ofComplex_apply_of_im_pos hMapAux4, ofComplex_apply_of_im_pos hImAux, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -hDivEqComplex

end ArithmeticResults
