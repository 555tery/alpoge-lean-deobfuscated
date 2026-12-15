/- Reading edition
Identifies embedded cotangent evaluations, minors, and minor ratios with formal power
series expressions and derives coefficient identities for commuting lifted derivations.
-/

module
public import P.Consequences.F.FormalCotangentMinorsAndRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

private theorem map_aeval_eq_algebra_map_aeval {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (indexedWittVariables : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (hXiCoords : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (indexedWittVariables l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [hXiCoords]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (indexedWittVariables l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem map_triple_form_eq_formal_entry {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (indexedWittVariables : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hZAux14 : Z.o = o)
    (hXiCoords : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (ν : Fin Z.n ≃ T)
    (hZEval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.tripleForm ω a (Z.D s)) = algebraMap _ _ (formalCotangentEntry ω o w indexedWittVariables a (ν s)) := by
  subst hZAux14
  simp only [NormalizedFunctionField.tripleForm, formalCotangentEntry, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_aeval_eq_algebra_map_aeval Z T w indexedWittVariables e hXiCoords, hZEval s _ _ (hXiCoords l)]

theorem map_triple_form_eq_sum_formal_entries {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (indexedWittVariables : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hZAux14 : Z.o = o)
    (hXiCoords : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (V : Derivation ℚ Z.K Z.K)
    (hPairRel : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, hPairRel t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.tripleForm ω a V) = algebraMap _ _ (∑ t, hPairRel t * formalCotangentEntry ω o w indexedWittVariables a t) := by
  subst hZAux14
  simp only [NormalizedFunctionField.tripleForm, formalCotangentEntry, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_aeval_eq_algebra_map_aeval Z T w indexedWittVariables e hXiCoords, hV _ _ (hXiCoords l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem map_minor_eq_formal_minor {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (indexedWittVariables : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hZAux14 : Z.o = o)
    (hXiCoords : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (ν : Fin Z.n ≃ T)
    (hZEval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I) = algebraMap _ _ (formalCotangentMinor ω o w indexedWittVariables ν I) := by
  simp only [NormalizedFunctionField.selectedRowDet, formalCotangentMinor, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [map_triple_form_eq_formal_entry ω o Z T w indexedWittVariables e hZAux14 hXiCoords ν hZEval]

theorem map_minor_ratio_eq_formal_ratio {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (indexedWittVariables : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hZAux14 : Z.o = o)
    (hXiCoords : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (ν : Fin Z.n ≃ T)
    (hZEval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (formalCotangentMinor ω o w indexedWittVariables ν I₀) ≠ 0) :
    e (Z.ratio_const_of_sq_eq ω I₀ I) = algebraMap _ _ (formalMinorRatio ω o w indexedWittVariables ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (formalCotangentMinor ω o w indexedWittVariables ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (formalCotangentMinor ω o w indexedWittVariables ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [NormalizedFunctionField.ratio_const_of_sq_eq, map_div₀, map_minor_eq_formal_minor ω o Z T w indexedWittVariables e hZAux14 hXiCoords ν hZEval,
    map_minor_eq_formal_minor ω o Z T w indexedWittVariables e hZAux14 hXiCoords ν hZEval, formalMinorRatio, map_mul, hinv, div_eq_mul_inv]

theorem lift_coeff_identity_of_commuting {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (indexedWittVariables : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (hXiCoords : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) {d : ℕ} (baseIndex12 : ι)
    (hcov : ∀ i, i = baseIndex12 ∨ ∃ l, i = indexedWittVariables l) (x : ι → F)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (cLift : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, cLift j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', cLift i t' * MvPowerSeries.pderiv t' (cLift j t) =
      ∑ t', cLift j t' * MvPowerSeries.pderiv t' (cLift i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [hShiftX3 t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, hwBase, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [hXiCoords l, ← hl]
    have hEvalLift3 : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (cLift j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (hEvalLift3 j), ← hV j _ _ (hEvalLift3 i), hc]

end ArithmeticResults.GeneratedCotangent2
