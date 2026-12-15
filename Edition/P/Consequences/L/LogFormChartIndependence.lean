/- Reading edition
Shows that the tangent-vector expression built from chart coefficients and quotient
derivatives (yₗx_b − xₗy_b)/x_b² gives the same value in any two charts where the base
coordinates are nonzero.
-/

module
public import P.Consequences.I.InvariantDifferentialsFromDualNumbers
public import P.Consequences.U.UniversalPairsOfChartPoints

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial TrivSqZeroExt InfinitesimalFormExistence CotangentRealizationReduction

namespace ProjectiveGroupFunctor
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem log_form_eq_across_charts (hρ : Homogeneous2 ρ) (hContained : T.DescribesInfinitesimalDifference o e c)
    {x y : Fin (r + 1) → L} (hxy : ArithmeticCore.Specialization16.IsTangentData ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.degreeBound30 b) (hc' : T.degreeBound30 b') (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, hxySpec⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have hDataZ : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [aeval_dual_number_eq_sum, (hxySpec i).1, (hxySpec i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have hSizeRelation : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have hRhoAux5 : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_homogeneous hd, hDataZ, mul_zero]
  obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (x := s b • Z) (hc) (by simpa using hs b hb) (hRhoAux5 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.FieldInequalityAt P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have hwEq : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [hwEq] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_homogeneous hd, (hxySpec i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.exists_point_of_chart_solution (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.Has2 Q x := by simpa [smul_smul, hb] using has_const_smul T (has_of_chart_coordinates T hQ) hb
  have hQ' := PolynomialSubtractionLawExistence.chart_rep_of_normalize T hQx (hc') hb'
  have e1 := hContained L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hSizeRelation b hb]; exact hP) (T.mapsTo3 _ hQ)
  have e2 := hContained L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hSizeRelation b' hb']; exact hP') (T.mapsTo3 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (chart_coords_unique T e1 e2) a)


end ProjectiveGroupFunctor
end ArithmeticResults.LogCotangent2
