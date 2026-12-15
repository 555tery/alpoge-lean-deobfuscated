/- Reading edition
Relates renamed integer polynomials to specialisation at θ and proves that tangent minors
of power-series solutions admit bounded polynomial numerators matching powers of the
Jacobian determinant times the minor.
-/

module
public import P.Consequences.T.TangentVectorsFromFormalDerivatives
public import P.Consequences.E.EvaluatedCotangentTangentMinor
public import P.Vojta.P.PolynomialCoefficientNormEstimates
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
public import P.Consequences.E.EvaluationAfterParameterSpecialization
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private theorem aeval_rename_eq_specialise {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (indexedWittVariables : Fin (r + 1) → ι) (thetaParam : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y thetaParam = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim thetaParam indexedWittVariables) q) =
      aeval (y ∘ indexedWittVariables) (specialise2 θ q) := by
  rw [aeval_rename,
    aeval_eq_aeval_specialise θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim thetaParam indexedWittVariables) hy]
  rfl

private theorem card_mul_bound_le_tower {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ Vojta.shiftedPowerTower m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ Vojta.shiftedPowerTower m := by
      unfold Vojta.shiftedPowerTower
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem exists_bounded_minor_numerators {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {Index3 : Type} [Fintype Index3] {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ)
    (hD : DataOfSize2 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (indexedWittVariables : Fin (r + 1) → ι) (thetaParam : ι)
    (hxc : ∀ l, x (indexedWittVariables l) = z l) (hxSpec9 : x thetaParam = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwAux11 : w thetaParam = algebraMap F (MvPowerSeries T F) (x thetaParam))
    (Z : NormalizedFunctionField k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hZAux14 : Z.o = o) (hEmbedXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l)))
    (hEmbedCompat : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (leftKer : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, Bounded2 (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w leftKer * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, Bounded2 (Vojta.shiftedPowerTower m) (P I)) ∧
      (∀ I, e (Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w leftKer) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x leftKer ^ Z.n * evaluatedCotangentMinor ω z o (formalTangentCoordinate w) indexedWittVariables ν I := by
  classical
  have hLogEq := hD.r_succ_le_size
  choose q hqb hq using hD.exists_bounded_specialisation_eq_coeff
  have hThetaEval8 : w thetaParam = algebraMap k (MvPowerSeries T F) θ := by
    rw [hwAux11, hxSpec9, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have hWeightLeFour : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim thetaParam indexedWittVariables) (q a o l)) =
      aeval (fun l' => w (indexedWittVariables l')) (ω.c a o l) := fun a l => by
    have h := aeval_rename_eq_specialise θ indexedWittVariables thetaParam w hThetaEval8 (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim thetaParam indexedWittVariables) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [aeval_rename_eq_specialise θ indexedWittVariables thetaParam x hxSpec9, hq, show x ∘ indexedWittVariables = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim thetaParam indexedWittVariables) (q (I i) o l) * N (ν s) (indexedWittVariables l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, Bounded2 (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := Bounded2.sum2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        Bounded2.mul (Bounded2.mono hgm
          (Bounded2.rename (fun o' : Option (Fin (r + 1)) => o'.elim thetaParam indexedWittVariables) (hqb (I i) o l)))
          (hN (ν s) (indexedWittVariables l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact Bounded2.mono (by omega) hsum
    have hDetAux4 := Bounded2.det (Q I) hentry
    rw [Fintype.card_fin] at hDetAux4
    exact Bounded2.mono (card_mul_bound_le_tower hn) hDetAux4
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w leftKer) * e (Z.tripleForm ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [embedding_tripleForm_eq Z ω e (fun l => w (indexedWittVariables l)) hEmbedXi ν hEmbedCompat, hZAux14, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, hWeightLeFour]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.tripleForm ω (I i) (Z.D s)))
      (A (aeval w leftKer))
    rw [Fintype.card_fin] at hs
    rw [show Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.tripleForm ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * formalTangentCoordinate w (ν s) (indexedWittVariables l)) (aeval x leftKer)
    rw [Fintype.card_fin] at hs
    rw [evaluatedCotangentMinor, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← formal_tangent_of_cleared_pderiv x w hw0 leftKer _ (ν s) (indexedWittVariables l) (hDN _ _)]
    ring

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
