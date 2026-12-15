/- Reading edition
Divides by a homogeneous polynomial monic in the first variable and extracts homogeneous
components to obtain remainder coefficients of degrees D − j.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial Polynomial

namespace HomogeneousMonicDivision

attribute [local instance] MvPolynomial.gradedAlgebra

theorem degree_cons {q : ℕ} (i : ℕ) (s : Fin q →₀ ℕ) :
    (Finsupp.cons i s).degree = i + s.degree := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ]

theorem fin_succ_equiv_monic_nat_degree {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) :
    (finSuccEquiv K q f).Monic ∧ (finSuccEquiv K q f).natDegree = m := by
  have hle : (finSuccEquiv K q f).natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    ext s
    rw [finSuccEquiv_coeff_coeff]
    simp
    by_contra hNonzero
    have hd : (Finsupp.cons N s).degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hf hNonzero
    rw [degree_cons] at hd
    omega
  have hc : (finSuccEquiv K q f).coeff m = 1 := by
    ext s
    rw [finSuccEquiv_coeff_coeff, MvPolynomial.coeff_one]
    by_cases hs : s = 0
    · subst hs
      have : (Finsupp.cons m (0 : Fin q →₀ ℕ)) = Finsupp.single 0 m := by
        ext i; cases i using Fin.cases <;> simp
      simp [this, h1]
    · simp only [Ne.symm hs, ite_false]
      by_contra hNonzero
      have hd : (Finsupp.cons m s).degree = m := by
        rw [Finsupp.degree_eq_weight_one]; exact hf hNonzero
      rw [degree_cons] at hd
      have : s.degree = 0 := by omega
      exact hs ((Finsupp.degree_eq_zero_iff s).1 this)
  have hMon := Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle hc
  refine ⟨hMon, le_antisymm hle ?_⟩
  exact Polynomial.le_natDegree_of_ne_zero (by simp [hc])

theorem decompose_eq_homogeneous_component {σ K : Type} [Field K] (p : MvPolynomial σ K) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ K) p n : MvPolynomial σ K) = homogeneousComponent n p :=
  decomposition.decompose'_apply p n

theorem homogeneous_component_mul_homogeneous {σ K : Type} [Field K] {m D : ℕ} (p : MvPolynomial σ K)
    {φ : MvPolynomial σ K} (hφ : φ.IsHomogeneous m) (hMD : m ≤ D) :
    homogeneousComponent D (p * φ) = homogeneousComponent (D - m) p * φ := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (homogeneousSubmodule σ K) (a := p) (n := D)
    ((mem_homogeneousSubmodule m φ).2 hφ) hMD
  rwa [decompose_eq_homogeneous_component, decompose_eq_homogeneous_component] at this

theorem homogeneous_component_X_pow_rename {K : Type} [Field K] {q D : ℕ} (j : ℕ) (hj : j ≤ D)
    (ρ : MvPolynomial (Fin q) K) :
    homogeneousComponent D (X 0 ^ j * rename Fin.succ ρ) =
      X 0 ^ j * rename Fin.succ (homogeneousComponent (D - j) ρ) := by
  have := DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule (Fin (q + 1)) K)
    (b := rename Fin.succ ρ) (n := D) ((mem_homogeneousSubmodule j _).2 (isHomogeneous_X_pow 0 j)) hj
  rwa [decompose_eq_homogeneous_component, decompose_eq_homogeneous_component, ← rename_homogeneousComponent] at this

theorem fin_succ_equiv_rename_succ9 {K : Type} [Field K] {q : ℕ} (ρ : MvPolynomial (Fin q) K) :
    finSuccEquiv K q (rename Fin.succ ρ) = Polynomial.C ρ := by
  have key : ((finSuccEquiv K q).toAlgHom.comp (rename Fin.succ)) = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [finSuccEquiv_X_succ]
  exact congrArg (fun F => F ρ) key

theorem exists_division_by_monic_homogeneous {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K} (hm : 0 < m)
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) (g : MvPolynomial (Fin (q + 1)) K) :
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (ρ : Fin m → MvPolynomial (Fin q) K),
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (ρ j) := by
  obtain ⟨hMon, hdeg⟩ := fin_succ_equiv_monic_nat_degree hf h1
  set e := finSuccEquiv K q
  set F := e f
  set G := e g
  have hOneLeF : F ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdeg
    omega
  have hlt : (G %ₘ F).natDegree < m := hdeg ▸ Polynomial.natDegree_modByMonic_lt G hMon hOneLeF
  refine ⟨e.symm (G /ₘ F), fun j => (G %ₘ F).coeff j, ?_⟩
  have hsum : e.symm (G %ₘ F) = ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ ((G %ₘ F).coeff j) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (G %ₘ F) hlt]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, ← finSuccEquiv_X_zero, ← fin_succ_equiv_rename_succ9, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply, mul_comm]
  calc g = e.symm G := (e.symm_apply_apply g).symm
    _ = e.symm (G %ₘ F + F * (G /ₘ F)) := by rw [Polynomial.modByMonic_add_div]
    _ = _ := by
      rw [map_add, map_mul, hsum, AlgEquiv.symm_apply_apply]
      ring

end HomogeneousMonicDivision

theorem homogeneous_monic_division : HomogeneousMonicDivision := by
  intro K _ q m D f g hm hMD hf h1 hg
  obtain ⟨h₀, ρ, hDivEq2⟩ := HomogeneousMonicDivision.exists_division_by_monic_homogeneous hm hf h1 g
  refine ⟨homogeneousComponent (D - m) h₀, fun j => homogeneousComponent (D - j) (ρ j),
    fun j => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc g = homogeneousComponent D g := (homogeneousComponent_eq_self hg).symm
    _ = _ := by
      rw [hDivEq2, map_add, map_sum, HomogeneousMonicDivision.homogeneous_component_mul_homogeneous h₀ hf hMD]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        HomogeneousMonicDivision.homogeneous_component_X_pow_rename (j : ℕ) (by omega) (ρ j)

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
