/- Reading edition
Shows that a homogeneous binary form Δ and a form Φ that never vanishes at the nontrivial
zeros of Δ share only constant common divisors.
-/

import P.Arithmetic.P.PlaneCurveShearChart
import P.Arithmetic.B.BinaryFormsAndSylvesterRank

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_dehomogenize2 {K : Type} [Field K] (P : BinaryPolynomial K) (s : K) :
    (dehomogenize P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp dehomogenize = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun key P

private theorem eval_aeval_eq_eval_comp4 {K : Type} [Field K] (g : Fin 2 → BinaryPolynomial K) (v : Fin 2 → K) (P : BinaryPolynomial K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) = MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem common_divisor_degree_zero_of_no_common_zero {D : ℕ} {Δ Φ : BinaryPolynomial F} (hΔ : Δ.IsHomogeneous D) (hDeltaNeZero6 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : BinaryPolynomial F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra hIndexWeightEq
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2) (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with hDeltaMapDef
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with hPhiAux
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have hDeltaNeZero : Δ' ≠ 0 := fun h0 => hDeltaNeZero6 (hinj (by rw [← hDeltaMapDef, h0, map_zero]))
  have hHomog : Δ'.IsHomogeneous D := hΔ.map _
  have hMappedNeZero : dehomogenize Δ' ≠ 0 := fun h0 =>
    hDeltaNeZero (dehomogenize_injective_of_hom hHomog (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (dehomogenize Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hMappedNeZero (Polynomial.funext fun r => by simp [hc r])
  rw [eval_dehomogenize2] at hc
  set g : Fin 2 → BinaryPolynomial (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have hAevalComp : ∀ P : BinaryPolynomial (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hAevalHomog : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := hHomog.aeval g hgh
  have hEvalNeZero : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have hEvalZeroOne : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [eval_aeval_eq_eval_comp4, hEvalZeroOne]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hConst : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← hAevalComp h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', hConst, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using (congrArg (fun p : BinaryPolynomial (AlgebraicClosure F) => p.coeff 0) hConst).symm)
    exact hIndexWeightEq (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := dehomogenize_degree_of_dvd hAevalHomog hEvalNeZero hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (dehomogenize (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have hEvalOneT : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have hEvalZero : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← hEvalOneT, ← eval_aeval_eq_eval_comp4, ← eval_dehomogenize2]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases hScalarCondition : t = 0
    · right
      simp [hScalarCondition]
    · exact Or.inl hScalarCondition
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [hDeltaMapDef, hq, map_mul, map_mul, ← hh', hEvalZero, zero_mul]
  · rw [hPhiAux, hr, map_mul, map_mul, ← hh', hEvalZero, zero_mul]

end ArithmeticCore.ControlledApproximation.heights
