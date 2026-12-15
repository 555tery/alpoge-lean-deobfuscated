/- Reading edition
Uses algebraically independent shifted power series and algebraic closure to construct
bounded generic lifts whose specialization preserves nonvanishing of integer polynomials
within a prescribed bound.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.N.NonexceptionalRegularSubsystem
public import P.Consequences.N.NonvanishingUnderSpecialisation
public import P.Consequences.F.FormalLiftsOfRegularPolynomialSystems
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace BoundedGenericLift

private theorem map_aeval_of_commutes3 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem independent_shifted_power_series {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (hShiftEq16 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have hMapEq12 : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (map_aeval_of_commutes3 (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [hMapEq12, map_eq_zero_iff _ hinj] at hP
  simp only [hShiftEq16] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with hQDef
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [hQDef, map_aeval_of_commutes3 _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := map_aeval_of_commutes3 (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← hQDef, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem is_algebraic_adjoin_of_alg_of_size {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize2 g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, hHNonneg, -, hH⟩ := hx
  refine not_not.mp fun h => hHNonneg ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem le_iterate_effective_bound (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (GeneratedCotangent2.Vojta.eliminationStep w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem add_two_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (add_two_le_growth hG b)

theorem iterate_effective_bound_le_growth {G : ℕ → ℕ} (hG : Good G) (j b : ℕ) :
    (GeneratedCotangent2.Vojta.eliminationStep fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have auxiliaryBlockCompatibility := le_growth3 hG
  have hPowBound8 : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have hDistLe2 : ∀ M, GeneratedCotangent2.Vojta.eliminationStep (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (auxiliaryBlockCompatibility _), hS, hS]
    simp only [GeneratedCotangent2.Vojta.eliminationStep, GeneratedCotangent2.Vojta.eliminationBound, hw]
    refine max_le (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 54 M) ?_
    exact (hPowBound8 _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (hDistLe2 _).trans ((hG.1.iterate 54) ih)

theorem generic_lift_growth_bound {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((GeneratedCotangent2.Vojta.eliminationStep fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := hIndexJ.1
  have auxiliaryBlockCompatibility := le_growth3 hG
  have hLeAux4 : jump2 G g ≤ G' g := by simpa using hIndexJ.2 g
  refine le_trans ?_ hLeAux4
  have hmono := fun n => hG.1.iterate n
  have hCount : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := add_two_le_growth hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have hMulLe15 : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have hIterate2 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) hMulLe15
    nlinarith
  calc G^[50] (G ((GeneratedCotangent2.Vojta.eliminationStep fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((GeneratedCotangent2.Vojta.eliminationStep fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (iterate_effective_bound_le_growth hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (add_two_le_growth hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by omega) g

theorem aeval_map_eq_zero_iff {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem aeval_map_int {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem aeval_int_algebra_eq {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def liftToAdjoinClosure (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem aeval_liftToAdjoinClosure_zero_iff {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (liftToAdjoinClosure E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let HasThreeStepBoxReduction : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (aeval_map_eq_zero_iff (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective HasThreeStepBoxReduction q).trans
    (aeval_map_eq_zero_iff L.val Subtype.val_injective HasThreeStepBoxReduction q).symm

theorem transcendenceBasis_adjoinClosure {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => liftToAdjoinClosure E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => liftToAdjoinClosure E w t)) (liftToAdjoinClosure E w l)) :
    IsTranscendenceBasis E fun t : T => liftToAdjoinClosure E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set IsTrivialOn := IntermediateField.adjoin E (Set.range fun t : T => liftToAdjoinClosure E w t)
  have hGeneratorsAlg : ∀ l, IsIntegral IsTrivialOn (liftToAdjoinClosure E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin IsTrivialOn (Set.range (liftToAdjoinClosure E w))
  haveI hN : Algebra.IsAlgebraic IsTrivialOn N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact hGeneratorsAlg l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, IsTrivialOn.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have hAllAlgebraic : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨hAllAlgebraic⟩
  exact Algebra.IsAlgebraic.trans IsTrivialOn N Ω

end BoundedGenericLift

theorem bounded_generic_lift_reduction : GenericLiftReduction := by
  classical
  intro G G' hIndexJ hT g ι E _ _ _ x hcard
  have hG : Good G := hIndexJ.1
  have hL : Size2.BoxEstimates G := hT.1
  have hELe6 : Field.JacobianStatement := hT.2.1
  have hPolySpec4 : IsRegularSystemAt (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v hWitness _ => funext fun l => hWitness l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    GeneratedCotangent2.Vojta.exists_nonexceptional_regular_system (m₀ := g + 1) hPolySpec4
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (GeneratedCotangent2.Vojta.eliminationStep fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have hMemSpan : g + 1 ≤ M := BoundedGenericLift.le_iterate_effective_bound _ _ _
  have hFintypeCard : Fintype.card ι ≤ M := hcard.trans hMemSpan
  have hMLe7 : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (BoundedGenericLift.le_growth3 hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, hNonneg6, hBetaT2, hb⟩ := GeneratedCotangent2.exists_formal_lift_of_regular_system T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have hIndepAux9 : AlgebraicIndependent E (fun t : T => w' t) :=
    BoundedGenericLift.independent_shifted_power_series T x b hBetaT2
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := BoundedGenericLift.liftToAdjoinClosure E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hAux : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (BoundedGenericLift.aeval_liftToAdjoinClosure_zero_iff w' q).trans
      (BoundedGenericLift.aeval_map_eq_zero_iff (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have hPointSpec8 : SpecializesPolynomialRelations E W x := by
    intro q hq
    have h := BoundedGenericLift.map_aeval_of_commutes3 (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(hAux q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext hNonneg6] at h
    exact h.symm
  have hspec : Specialises2 W x := by
    intro f hf
    have h := hPointSpec8 (map (algebraMap ℤ E) f) ((BoundedGenericLift.aeval_map_int W f).trans hf)
    rwa [BoundedGenericLift.aeval_map_int] at h
  have hRestrictionAux3 := fun i (hi : i ∉ T) => (BoundedGenericLift.aeval_map_int W (ρ i)).symm.trans
    ((hAux _).2 ((BoundedGenericLift.aeval_map_int b (ρ i)).trans
      ((BoundedGenericLift.aeval_int_algebra_eq _ _ b (ρ i)).trans (hb i hi))))
  have hAlgIndep9 : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val hIndepAux9
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have hIndep4 : AlgebraicIndependent ℚ (fun t : T => W t) := hAlgIndep9.restrictScalars (algebraMap ℚ E).injective
  have hRestrictionSpec := hELe6 ι Ω E T ρ W x hspec hRestrictionAux3 hxs
  have hsize : ∀ l, AlgOfSize2 (G M) (fun t : T => W t) (W l) := hL.simple_root_condition M ι Ω T ρ W hFintypeCard hbs hRestrictionSpec
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, hPointSpec8, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (hMemSpan.trans (BoundedGenericLift.le_growth3 hG M))
  · exact BoundedGenericLift.generic_lift_growth_bound hIndexJ g j hjc
  · exact BoundedGenericLift.transcendenceBasis_adjoinClosure w' T hAlgIndep9 fun l =>
      BoundedGenericLift.is_algebraic_adjoin_of_alg_of_size hAlgIndep9 (hsize l)
  · intro h hh hNonzero
    exact GeneratedCotangent2.Vojta.aeval_ne_zero_of_specialises hL.norm hL.simple_root_condition hELe6 hxs
      (fun i hi => (hbs i hi).mono hMLe7) (hFintypeCard.trans hMLe7) W hspec hRestrictionAux3 hIndep4 hex h hh hNonzero

end ArithmeticResults.LogCotangent2
