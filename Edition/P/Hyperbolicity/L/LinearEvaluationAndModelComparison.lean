/- Reading edition
Expands evaluation of a finite linear combination and relates complex polynomial
evaluation to algebra evaluation in a comparison of imported models.
-/

import P.Hyperbolicity.C.ConeFromSmoothModelCharts
import P.Hyperbolicity.A.ArithmeticDataFromChartGenerators
import P.Hyperbolicity.C.CompatibleConeArithmeticAssembly
import P.Hyperbolicity.A.ArithmeticFormsAndValuationBounds
import P.Hyperbolicity.H.HomogenizationAndCoordinateLifts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k : Type} [Field k] [Algebra k ℂ] {N : ℕ}

omit [Algebra k ℂ] in
theorem eval_sum_smul {K : Type} [Field K] [Algebra k K] {ι : Type} (t : Finset ι) (c : ι → K)
    (w : ι → TwistedDerivation k K) (y : K) :
    twistedApply (∑ i ∈ t, c i • w i) y = ∑ i ∈ t, c i * twistedApply (w i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [twistedApply]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [twistedApply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring

theorem eval_map_algebraMap_eq_aeval (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [MvPolynomial.eval_map, aeval_def]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

namespace ArithmeticCore.Hyperbolic2.Log2

open LinearEvaluation

theorem linear_eval_model_comparison_step : RightPointwiseCondition := by
  intro hCMul _ hT3 hFAux k K _ _ _ _ Y₀ Y n s d g hK hg hlog
  have : CharZero k := (algebraMap k ℂ).charZero
  choose hLocalExists2 b₀ hb₀ hloc using fun b => isSmoothMonomialModel.local hlog b
  have hS : ProductCompatibility Y₀ Y g d n b₀ := ⟨hK, hg, hLocalExists2, hb₀, hloc⟩
  obtain ⟨D⟩ := arithmeticData_nonempty hS hT3 hFAux
  obtain ⟨C₀, G, hG, hGAtX, hC₀⟩ := exists_cone_of_smooth_charts Y hK hLocalExists2
  have hPeriod : ∀ y ∈ C₀.periodPoints2, y ≠ 0 ∧ ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
      F.IsHomogeneous e → aeval Y.x F = 0 → aeval y F = 0 := fun y hy => (hC₀ y).1 hy
  have hExistsCoeffs3 : ∀ i l, ∃ A : Fin D.S → MvPolynomial (Fin (Y.M + 1)) ℂ, ∀ y ∈ C₀.periodPoints2,
      MvPolynomial.eval y (∑ j, map (algebraMap k ℂ) (D.σ i j) *
        pderiv j (map (algebraMap k ℂ) (D.B l))) =
      MvPolynomial.eval y (∑ l', A l' * map (algebraMap k ℂ) (D.B l')) := by
    intro i l
    obtain ⟨A, hA, hAx⟩ := D.eval_pairing_cancels i l
    refine ⟨fun l' => map (algebraMap k ℂ) (A l'), fun y hy => ?_⟩
    have hH : (∑ j, D.σ i j * pderiv j (D.B l) - ∑ l', A l' * D.B l').IsHomogeneous
        (D.e + D.eB - 1) := by
      have h1 := D.hOneLeE7
      have h2 := D.heBPos
      refine IsHomogeneous.sub ?_ ?_
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (D.hSigmaHom i j).mul ((D.hBHom l).pderiv (i := j))
        convert this using 1
        omega
      · refine IsHomogeneous.sum _ _ _ fun l' _ => ?_
        have := (hA l').mul (D.hBHom l')
        convert this using 1
        omega
    have := (hPeriod y hy).2 _ _ hH (by rw [map_sub, hAx, sub_self])
    rw [map_sub, sub_eq_zero] at this
    have e1 : (∑ j, map (algebraMap k ℂ) (D.σ i j) * pderiv j (map (algebraMap k ℂ) (D.B l))) =
        map (algebraMap k ℂ) (∑ j, D.σ i j * pderiv j (D.B l)) := by
      simp only [map_sum, map_mul, pderiv_map]
    have e2 : (∑ l', map (algebraMap k ℂ) (A l') * map (algebraMap k ℂ) (D.B l')) =
        map (algebraMap k ℂ) (∑ l', A l' * D.B l') := by
      simp only [map_sum, map_mul]
    rw [e1, e2, eval_map_algebraMap_eq_aeval, eval_map_algebraMap_eq_aeval]
    exact this
  let C : Pair (Y.M + 1) n :=
    { toCone := C₀, R := D.R, P := D.P, s := D.S, e := D.e, k := D.kf
      field := fun i l => map (algebraMap k ℂ) (D.σ i l)
      value := fun i a => map (algebraMap k ℂ) (D.θ i a)
      euler := fun a => map (algebraMap k ℂ) (D.u a)
      basePolys := fun l => map (algebraMap k ℂ) (D.B l)
      degrees := ⟨fun i l => (D.hSigmaHom i l).map _, fun i a => (D.hThetaHom i a).map _,
        fun a => (D.hUHom a).map _⟩
      eval_pairing_cancels := hExistsCoeffs3
      fibre := assemble_compatible_cone_data hCMul hS D C₀ G hG hGAtX hC₀ }
  refine ⟨C, fun a => (D.ω a).comp (LinearMap.inl K _ _), fun a => D.ω a (0, 1),
    ⟨hC₀, D.σ, D.θ, D.u, fun i l => rfl, fun i a => rfl, fun a => ⟨rfl, (D.hUEval3 a).symm⟩, ?_⟩,
    arithmetic_forms_valuation_condition hS D, ?_⟩
  · intro E
    obtain ⟨c, hc⟩ := exists_derivation_linear_combination hS D E
    refine ⟨c, fun l => ?_, fun a => ?_⟩
    · have := congrArg (fun w : TwistedDerivation k K => twistedApply w (Y.x l)) hc
      simp only [eval_sum_smul] at this
      simp only [D.hSigmaEval2]
      rw [this]
      simp [twistedApply]
    · rw [show ((D.ω a).comp (LinearMap.inl K _ _)) E = D.ω a (E, 0) from rfl, ← hc, map_sum]
      simp only [D.hThetaEval3, map_smul, smul_eq_mul]
      rfl
  · rintro y ⟨hy, hB⟩
    exact exists_homogeneous_coordinate_lift hS D y (hPeriod y hy).2 (hPeriod y hy).1 hB

end ArithmeticCore.Hyperbolic2.Log2
