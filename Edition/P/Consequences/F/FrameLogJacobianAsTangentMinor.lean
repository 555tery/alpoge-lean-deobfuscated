/- Reading edition
Constructs auxiliary polynomial and tangent data identifying specialized frame logarithmic
Jacobians with tangent logarithmic minors after reindexing the coordinates.
-/

module
public import P.Consequences.C.CotangentMinorNormsAndFrameBounds
public import P.Vojta.S.SpecializationAndDeterminantBounds
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma derivation_aeval_int2 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    derivation_aeval_number_field (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem exists_frame_log_jacobian_data {G : ℕ → ℕ} (hG : Good G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : CotangentGenerators ρ) (hData4 : DataOfSize2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : ChartVariable r B ≃ σ ⊕ ν) (τ : Fin uniformThetaSelfBound.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ uniformThetaSelfBound.m ∧ (∀ i, Bounded2 uniformThetaSelfBound.m (ρ' i)) ∧ IsTangentData ρ' x' v' ∧
      (∀ i, x' (eq i) = chartPoint θ qs e z o i) ∧ ¬ Exceptional2 (chartGrowthBound G uniformThetaSelfBound.m) (x' ∘ Sum.inl) ∧
      ∀ φ : ArithmeticCore.V.RationalPoint2 uniformThetaSelfBound.Z.K F, (∀ i, uniformThetaSelfBound.w i ∈ φ.A ∧
          φ.val (uniformThetaSelfBound.w i) = chartPoint θ qs e z o i) →
        (∀ j i, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i) ∈ φ.A) → ∀ I : Fin uniformThetaSelfBound.Z.n → ChartVariable r B,
          specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ I =
              tangentLogMinor x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : ChartVariable r B → F := chartPoint θ qs e z o
  let σ := {c // c ∈ uniformThetaSelfBound.T}
  let ν := {c // c ∉ uniformThetaSelfBound.T}
  let eq : ChartVariable r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ uniformThetaSelfBound.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (uniformThetaSelfBound.residueMap i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have hxPrime4 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (uniformThetaSelfBound.residueMap i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, hxPrime4]
  have hZeroTerm : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, hxPrime4]
    exact uniformThetaSelfBound.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := uniformThetaSelfBound.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have hDetNeZero : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hNz2, hMove⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine hNz2 (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun hMove i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : IsTangentData ρ' x' v' := by
    refine ⟨hZeroTerm, hDetNeZero, fun s t => rfl, fun s i => ?_⟩
    have hComponents : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hDetNeZero]
    have hSolution := congrFun hComponents i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hSolution
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hSolution]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    uniformThetaSelfBound.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (card_chart_variable_le_growth hG hData4.r_succ_le_size).trans (hm₀.trans uniformThetaSelfBound.params_bounds)
  · exact fun i => (uniformThetaSelfBound.bounded i.1 i.2).rename _
  · exact uniformThetaSelfBound.notExceptional
  intro φ hφ hD I
  have hZetaEq : ζ = fun c => φ.val (uniformThetaSelfBound.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (eq.symm l)))) =
      v' (uniformThetaSelfBound.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := uniformThetaSelfBound.dual j (uniformThetaSelfBound.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w t.1)) - (if uniformThetaSelfBound.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = uniformThetaSelfBound.free.symm t
      · subst hj
        simp [φ.val_one2]
      · have hj' : uniformThetaSelfBound.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.val_zero2]
    · have hw : ∀ c, uniformThetaSelfBound.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval uniformThetaSelfBound.w (pderiv c (uniformThetaSelfBound.residueMap i.1)) ∈ φ.A := fun c =>
        (EvaluationTupleBounds.aeval_mem_and_val_aeval10 φ uniformThetaSelfBound.w hw _).1
      have hPointwise : ∀ c, φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w c)) *
          aeval (fun c => φ.val (uniformThetaSelfBound.w c)) (pderiv c (uniformThetaSelfBound.residueMap i.1)) =
          φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w c) * aeval uniformThetaSelfBound.w
              (pderiv c (uniformThetaSelfBound.residueMap i.1))) := fun c => by
        rw [φ.mem_and_val_mul (hD j c) (hmem c), (EvaluationTupleBounds.aeval_mem_and_val_aeval10 φ uniformThetaSelfBound.w hw _).2]
      have hfst : ∑ l, φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, hZetaEq, hPointwise]
        rw [← (EvaluationTupleBounds.sum_mem_and_val_sum3 φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← derivation_aeval_int2, uniformThetaSelfBound.rel i.1 i.2, map_zero, φ.val_zero2]
      rw [← htan.2.2.2 (uniformThetaSelfBound.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (uniformThetaSelfBound.free j) i,
        sub_self]
  rw [specializedLogDerivativeDet, tangentLogMinor, ← Matrix.det_submatrix_equiv_self uniformThetaSelfBound.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have hWitness := congrFun (hy (uniformThetaSelfBound.free.symm s)) (eq (I (uniformThetaSelfBound.free.symm t)))
  rw [Equiv.apply_symm_apply] at hWitness
  rw [← hWitness, hx', hZetaEq, Equiv.symm_apply_apply]

end Vojta

end ArithmeticResults.GeneratedCotangent2
