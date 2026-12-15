/- Reading edition
Extends rational linear maps to real vector spaces and characterizes compatibility with
period maps by commutation with rational projections of the complex structures.
-/

import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods
import P.AdditionalResults.S.SymplecticPeriodMatrixTransformation

namespace Jacobian2

open AbelianVarietyArithmetic Torsion5 Transcendence.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : ComplexSubfield} [NumberField M]
  {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ Torsion5.intLattice n)} {θ' : RatCharSpace n' → AlgNumbers}
  {Φ' : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n' ⧸ Torsion5.intLattice n')} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def rationalProjection (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] RatCharSpace n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def rationalEmbedding : RatCharSpace n →ₗ[ℚ] V n := (AddMonoidHom.mk' withTensor withTensor_add).toRatLinearMap

omit [Fintype n] in
theorem rationalProjection_smul_withTensor (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : RatCharSpace n) : rationalProjection l (t • withTensor a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [rationalProjection, withTensor, this]

omit [Fintype n] in
theorem eq_of_rationalProjection_eq {x y : V n} (h : ∀ l, rationalProjection l x = rationalProjection l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_compatible_integral_bases : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (RatCharSpace n)),
    (∀ i, withTensor (b' i) = b i) ∧ ∀ a ∈ Torsion5.intLattice n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [withTensor, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := RationalLattice.mem_int_lattice_iff.1 ha
    rcases i with i | i <;> simp

theorem withTensor_span_induction {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • withTensor a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_compatible_integral_bases (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_real_extension_commuting (φ : RatCharSpace n →ₗ[ℚ] RatCharSpace n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (withTensor a) = withTensor (φ a)) ∧
    ∀ l x, rationalProjection l (φ' x) = φ (rationalProjection l x) := by
  obtain ⟨b, b', e, -⟩ := exists_compatible_integral_bases (n := n)
  have k : ∀ a, b.constr ℝ (fun i => withTensor (φ (b' i))) (withTensor a) = withTensor (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => withTensor (φ (b' i))).restrictScalars ℚ).comp rationalEmbedding)
    (f₂ := rationalEmbedding.comp φ) fun i => by
      change b.constr ℝ _ (withTensor (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => withTensor_span_induction (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, rationalProjection_smul_withTensor, rationalProjection_smul_withTensor, map_smul]

end

structure PeriodComplexStructure (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → RatCharSpace n →ₗ[ℚ] RatCharSpace n) : Prop where
  p : ∀ a, P a = remaining_condition Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = rationalProjection l (J (withTensor a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem exists_period_complex_structure (h : CellAssignment Ω) : ∃ P J j, PeriodComplexStructure Ω P J j := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨J, hFirstCond, hSum8, hCubic⟩ := exists_positive_complex_structure h
  rw [← hP] at hFirstCond
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [hFirstCond, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [hFirstCond, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => rationalProjection l ∘ₗ J'.restrictScalars ℚ ∘ₗ rationalEmbedding, congrFun hP, hFirstCond,
    fun _ _ => rfl, fun a b => (hSum8 a b).2, hCubic⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → RatCharSpace n →ₗ[ℚ] RatCharSpace n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → RatCharSpace n' →ₗ[ℚ] RatCharSpace n'}

theorem PeriodComplexStructure.ratio_scalar_descends (h : PeriodComplexStructure Ω P J j) (h' : PeriodComplexStructure Ω' P' J' j') {φ : RatCharSpace n →ₗ[ℚ] RatCharSpace n'} :
    IsPeriodLinear Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := exists_real_extension_commuting φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := withTensor_span_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := withTensor_span_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (eq_of_rationalProjection_eq fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end Jacobian2
