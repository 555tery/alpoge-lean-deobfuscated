import RationalAbc.Elimination.AlgebraicallyClosedAssembly
import Mathlib

/-!
# Descent of elimination from an algebraic closure

Project 11, P.M63074. Original mathematics: Alpöge–Anonymous–Claude.
Extend scalars to the algebraic closure, choose a base-field linear
functional detecting a nonzero coefficient, and apply it coefficientwise.
The projection preserves the homogeneous degree and commutes with the
lift and multiplication by base-field polynomials. Naturality of Witt
derivatives ensures that membership in the derivative ideal descends.
The elimination theorem over algebraically closed fields is the sole
remaining mathematical input.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · line 94
def EliminationFromAlgebraicClosure : Prop := EliminationOverAlgebraicClosure → Certificates.Elimination

section projectCoefficients
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

-- Project 11 · P.M63074 · line 11 · adapted
private def projectCoefficients (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

-- Project 11 · P.M63074 · line 14 · adapted
private theorem coeff_project (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (projectCoefficients ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [projectCoefficients, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

-- Project 11 · P.M63074 · line 22 · adapted
private theorem project_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    projectCoefficients ℓ (F + G) = projectCoefficients ℓ F + projectCoefficients ℓ G := by
  ext b
  simp [coeff_project]

-- Project 11 · P.M63074 · line 27 · adapted
private theorem project_monomial (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    projectCoefficients ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_project, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

-- Project 11 · P.M63074 · line 36 · adapted
private theorem project_mul_base (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    projectCoefficients ℓ (map (algebraMap K L) F * G) = F * projectCoefficients ℓ G := by
  classical
  ext b
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_project, ← Algebra.smul_def, map_smul, smul_eq_mul]

end projectCoefficients

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
-- Project 11 · P.M63074 · line 49 · adapted
private theorem liftForm_C (R : Type) [Field R] (c : R) : liftForm p dep R (C c) = C c := by
  rw [liftForm, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
-- Project 11 · P.M63074 · line 53 · adapted
private theorem map_wittVariables_zero (l : ι) :
    map (algebraMap K L) ((wittVariables p dep K l).coeff 0) = (wittVariables p dep L l).coeff 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
-- Project 11 · P.M63074 · line 61 · adapted
private theorem map_liftForm (g : MvPolynomial ι K) :
    map (algebraMap K L) (liftForm p dep K g) = liftForm p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [liftForm, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [liftForm, aeval_X, map_pow, map_wittVariables_zero]

omit [Fact p.Prime] in
-- Project 11 · P.M63074 · line 71 · adapted
private theorem project_liftForm (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    projectCoefficients ℓ (liftForm p dep L h) = liftForm p dep K (projectCoefficients ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [project_monomial, e L c, e K (ℓ c), map_mul, map_mul, liftForm_C, liftForm_C]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [MvPolynomial.map_monomial, (algebraMap K L).map_one]
    rw [h1, ← map_liftForm, mul_comm, project_mul_base, ← monomial_zero', project_monomial, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, project_add, hf, hg, project_add, map_add]

-- Project 11 · P.M44118 · lines 233–240 · adapted via coefficientwise naturality
set_option maxHeartbeats 2000000 in
private theorem derivative_map_base (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p L I (MvPolynomial.map (algebraMap K L) Q) =
      MvPolynomial.map (algebraMap K L) (wittDerivative p K I Q) := by
  let f : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial L dep :=
    MvPolynomial.map (algebraMap K L)
  let g : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep →+*
      WittCoordinatePolynomial (WittCoordinatePolynomial L dep) dep := MvPolynomial.map f
  have hv (v : WittCoordIdx dep) :
      expandAtSum p dep L (X v) = g (expandAtSum p dep K (X v)) := by
    rw [Auxiliary.expand_X, Auxiliary.expand_X]
    have hleft :
        WittVector.map g (WittVector.map (C : WittCoordinatePolynomial K dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep)
          (wittVariables p dep K v.1.1)) =
        WittVector.map (C : WittCoordinatePolynomial L dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial L dep) dep)
          (wittVariables p dep L v.1.1) := by
      ext j
      rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
      by_cases hj : j < dep v.1.1
      · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj]
        simp [g, f]
      · simp [wittVariables, hj, g, f]
    have hright :
        WittVector.map g (wittVariables p dep (WittCoordinatePolynomial K dep) v.1.1) =
          wittVariables p dep (WittCoordinatePolynomial L dep) v.1.1 := by
      ext j
      rw [WittVector.map_coeff]
      by_cases hj : j < dep v.1.1
      · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj]
        simp [g]
      · simp [wittVariables, hj, g]
    rw [← WittVector.map_coeff, map_add, hleft, hright]
  have he : expandAtSum p dep L (f Q) = g (expandAtSum p dep K Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [f, g, expandAtSum, evalWitt, algebraMap_eq]
    | add P R hP hR => rw [map_add, map_add, hP, hR, map_add, map_add]
    | mul_X P v hP =>
      have hfX : f (X v) = X v := MvPolynomial.map_X _ _
      rw [map_mul, map_mul, hP, map_mul, map_mul, hfX, hv]
  rw [wittDerivative_eq_coeff, wittDerivative_eq_coeff]
  change (expandAtSum p dep L (f Q)).coeff I = f ((expandAtSum p dep K Q).coeff I)
  rw [he]
  exact coeff_map _ _ _

-- Project 11 · P.M63074 · line 83 · adapted
private theorem project_derivativeIdeal (ℓ : L →ₗ[K] K) {c : ℝ} {Q : WittCoordinatePolynomial K dep} {x : WittCoordinatePolynomial L dep}
    (hx : x ∈ derivativeIdeal p c (map (algebraMap K L) Q)) : projectCoefficients ℓ x ∈ derivativeIdeal p c Q := by
  suffices h : ∀ G : WittCoordinatePolynomial L dep, projectCoefficients ℓ (G * x) ∈ derivativeIdeal p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [derivative_map_base, mul_comm, project_mul_base]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show projectCoefficients ℓ (0 : WittCoordinatePolynomial L dep) = 0 by ext b; simp [coeff_project]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, project_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

-- Project 11 · P.M63074 · line 99 · adapted
theorem descend_elimination_to_base_field : EliminationFromAlgebraicClosure := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hγN
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ exactWeight p _ L 1 γ := by
    rw [exactWeight, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hγN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨projectCoefficients ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_project, e]
    rfl
  · rw [coeff_project, e, map_zero]
  · rw [← project_liftForm]
    exact project_derivativeIdeal ℓ hmem

-- Supply the separately verified ideal-power descent and homogeneous lift.
-- The level-zero reduction is the only remaining input at this boundary.
theorem elimination_of_level_zero_reduction (h : ReduceToLevelZero) :
    Certificates.Elimination :=
  descend_elimination_to_base_field
    (eliminate_over_algebraic_closure h ideal_power_descent homogeneous_lift_from_level_zero)

-- All preceding algebraic inputs are supplied by the integrated modules.
-- The original first-derivative criterion (P.M55106) remains explicit.
theorem elimination_of_nonzero_level_zero_derivative
    (hd : NonzeroLevelZeroDerivative) : Certificates.Elimination :=
  elimination_of_level_zero_reduction (reduce_to_level_zero_of_derivative hd)

end RationalAbcReading.Elimination
