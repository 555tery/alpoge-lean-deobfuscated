/- Reading edition
Defines tangent coordinates as constant coefficients of formal derivatives and verifies
their parameter normalization, linearized polynomial equations and tangency at the
specified projective point.
-/

module
public import P.Consequences.P.PolynomialPowerSeriesChainRule
public import P.Consequences.P.PowerSeriesEmbeddingOfTangentForms

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField MvPolynomial

def formalTangentCoordinate {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem constant_coeff_aeval2 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem constant_coeff_aeval_int2 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [constant_coeff_aeval2]
  simp only [hw0]

theorem formal_tangent_parameter_eq_delta {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    formalTangentCoordinate w s t = if s = t then 1 else 0 := by
  rw [formalTangentCoordinate, hShiftX3 t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem formal_tangent_jacobian_sum_eq_zero {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, formalTangentCoordinate w s j * aeval x (pderiv j (polys5 i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [LocalHeightEstimates.pderiv_aeval, map_zero, map_sum, map_mul, constant_coeff_aeval_int2 x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem formal_tangent_of_cleared_pderiv {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (leftKer N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w leftKer * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x leftKer * formalTangentCoordinate w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, constant_coeff_aeval_int2 x w hw0, constant_coeff_aeval_int2 x w hw0] at h'

theorem formal_tangent_at_projective_point {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzOne2 : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (indexedWittVariables : Fin (r + 1) → ι) (hxc : ∀ l, x (indexedWittVariables l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : NormalizedFunctionField k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (hEmbedXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (hRoot12 : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    ArithmeticCore.Specialization16.IsTangentData ρ z (fun l => formalTangentCoordinate w s (indexedWittVariables l)) := by
  have hZeroTerm : ∀ i, aeval (fun l => w (indexedWittVariables l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← embedding_aeval_eq Z e (fun l => w (indexedWittVariables l)) hEmbedXi, hRoot12, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (indexedWittVariables l)) p) = aeval z p := fun p => by
    rw [constant_coeff_aeval2]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [hzOne2] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, hZeroTerm, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hZeroTerm i)
    simp only [LocalHeightEstimates.pderiv_aeval, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
