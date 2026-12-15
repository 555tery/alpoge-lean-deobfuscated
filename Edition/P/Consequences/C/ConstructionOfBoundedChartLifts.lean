/- Reading edition
Combines generic lifting, specialization regularity, derivation bases, and bounded
specialization domains to construct chart lifts with a bounded annihilating polynomial for
the field generator.
-/

module
public import P.Consequences.E.EffectiveChartLiftData
public import P.Consequences.R.RegularityOfAugmentedChartEquations
public import P.Consequences.B.BoundedSpecializationOfRegularSystems
public import P.Vojta.G.GrowthIterationAndJumpClosure
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Vojta.S.SpecializationAndDeterminantBounds
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : ArithmeticCore.V.RationalPoint2 K F)

private theorem val_rat_cast [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.val_intCast2 (q.den : ℤ), ← φ.mem_and_val_mul hd hq, hnum, φ.val_intCast2]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem aeval_rat_mem_and_val_eq [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.mem_and_val_add hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.mem_and_val_mul (hq c) (pow_mem ha n), val_rat_cast φ c (hq c), φ.val_pow_of_mem4 ha]⟩

end Values

section Field

private theorem isAlgebraic_of_int_polynomial_root {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have hDataZ : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact hDataZ.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem minpoly_aeval_eq_zero_of_specialises {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : Specialises2 w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, hb3, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set normalForm3 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) normalForm3 = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) normalForm3) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) normalForm3 = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (normalForm3.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have hNonneg6 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb3)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left hNonneg6
  have hTheta : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hTheta (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem exists_alg_hom_of_minpoly_root {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem jacobian_det_ne_zero_of_regular_system2 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : IsRegularSystemAt T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro hDetAux4
  obtain ⟨v, hWitness, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetAux4
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply hWitness
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem exists_bounded_chart_lift2 {G : ℕ → ℕ} (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G)
    (hlift : Field.charZeroPolynomialStatement) (hgen : Field.JacobianStatement) (htan : Field.CharZeroFieldReduction)
    (hScale4 : Field.finiteFamilyBounds G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (hMapSpec7 : ∀ i, ∃ q, Bounded2 g q ∧ specialise2 θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded2 g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded2 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (ChartLift G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : Size2.SpecialisationVanishingBound G := hGrowthAux3.norm
  have hRegular5 : Size2.Unramified2 G := hGrowthAux3.simple_root_condition
  have hRatioNeZero : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', hMuSize, hMuPrimeSpec, hLimit, hBounded3, hcard⟩ := exists_bounded_regular_chart_system (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) hRatioNeZero
  refine ⟨μ', hMuSize, hMuPrimeSpec, ?_⟩
  obtain ⟨S⟩ := nonempty_effective_regular_lift (chartGrowthBound G) hlift hgen htan hRegular5 hLimit hBounded3 hcard
  set x : ChartVariable r B → F := chartPoint θ qs e z o with hx
  have hrel : ∀ i ∉ freeCoordinateVariables (B := B) o, aeval S.w (augmentedEquations μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have hEstimate48 : (ChartVariable.doubleLowerThreshold : ChartVariable r B) ∉ freeCoordinateVariables (B := B) o := by
    simp [freeCoordinateVariables, ChartVariable.doubleLowerThreshold, ChartVariable.coord2]
  have hMuPrimeNe : μ' ≠ 0 := by
    rintro rfl
    exact jacobian_det_ne_zero_of_regular_system2 hLimit
      (Matrix.det_eq_zero_of_row_eq_zero ⟨ChartVariable.doubleLowerThreshold, hEstimate48⟩ fun j => by
        simp [augmentedEquations, ChartVariable.doubleLowerThreshold])
  have hAlgebraic18 : IsAlgebraic ℚ (S.w ChartVariable.doubleLowerThreshold) := isAlgebraic_of_int_polynomial_root hMuPrimeNe (by
    simpa [augmentedEquations, ChartVariable.doubleLowerThreshold, aeval_rename, Function.comp_def] using hrel _ hEstimate48)
  obtain ⟨ψ, hψ⟩ := exists_alg_hom_of_minpoly_root (K := S.K) hθ
    (minpoly_aeval_eq_zero_of_specialises θ S.w x S.spec ChartVariable.doubleLowerThreshold rfl hAlgebraic18)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have hThetaMap : algebraMap k S.K θ = S.w ChartVariable.doubleLowerThreshold := hψ
  have hwB : ∀ b : B, S.w (ChartVariable.coord2 b) ≠ 0 := fun b h0 => by
    have := S.spec (X (ChartVariable.coord2 b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact hRatioNeZero b b.2 this
  have hquot : ∀ l (b : B),
      S.w (ChartVariable.differenceQuotient l b) = S.w (ChartVariable.coord2 l) / S.w (ChartVariable.coord2 b) := fun l b => by
    have h := hrel (ChartVariable.differenceQuotient l b) (by simp [freeCoordinateVariables, ChartVariable.differenceQuotient, ChartVariable.coord2])
    simp only [augmentedEquations, ChartVariable.differenceQuotient, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (ChartVariable.shift l b) = 1 + S.w (ChartVariable.differenceQuotient l b) := fun l b => by
    have h := hrel (ChartVariable.shift l b) (by simp [freeCoordinateVariables, ChartVariable.shift, ChartVariable.coord2])
    simp only [augmentedEquations, ChartVariable.shift, ChartVariable.differenceQuotient, map_sub, map_one, aeval_X] at h
    simp only [ChartVariable.shift, ChartVariable.differenceQuotient]
    linear_combination h
  have hDivEq2 : ∀ b : B,
      S.w (ChartVariable.sectionRatio b) = aeval S.w (renameToChartVariables qs) / S.w (ChartVariable.coord2 b) ^ e := fun b => by
    have h := hrel (ChartVariable.sectionRatio b) (by simp [freeCoordinateVariables, ChartVariable.sectionRatio, ChartVariable.coord2])
    simp only [augmentedEquations, ChartVariable.sectionRatio, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have hBase4 : S.w (ChartVariable.coord2 o) = 1 := by
    have h := hrel (ChartVariable.coord2 o) (by simp [freeCoordinateVariables, ChartVariable.coord2])
    simpa [augmentedEquations, ChartVariable.coord2, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (ChartVariable.coord2 l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (ChartVariable.coord2 l))
    have hCoord : ∀ l, S.w (ChartVariable.coord2 l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have hTheta7 : S.w ChartVariable.doubleLowerThreshold ∈ L := hThetaMap ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact hTheta7
      · exact hCoord l
      · exact (hquot l b).symm ▸ div_mem (hCoord l) (hCoord b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (hCoord l) (hCoord b))
      · refine (hDivEq2 b).symm ▸ div_mem ?_ (pow_mem (hCoord b) e)
        rw [aeval_rename_to_chart_variables]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [hTheta7, hCoord]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.hGenTop] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : NormalizedFunctionField k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (ChartVariable.coord2 l), o := o,
      one := hBase4, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (ChartVariable.doubleLowerThreshold : ChartVariable r B) ChartVariable.coord2 := by
    rintro (_ | a) (_ | a') h <;> simp_all [ChartVariable.doubleLowerThreshold, ChartVariable.coord2]
  have hIterOneLe : G^[1 + 3] S.m ≤ chartGrowthBound G S.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hIterTwelveLe : G^[12 + 3] S.m ≤ chartGrowthBound G S.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.le_growth_iterate 1 g).trans (S.params_bounds.trans (hG.le_growth_iterate 2 S.m))
  have hRhoEval2 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, hqRho⟩ := hMapSpec7 i
    have hζ : aeval x (renameToChartVariables q) = 0 := by
      rw [aeval_rename_to_chart_variables]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).aeval_const_mul (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← hqRho, aeval_specialise_option θ q (fun l => z l / z o)] at h1
      exact h1
    have hGen10 := S.aeval_eq_zero_of_bounded_relation hG 1 hIterOneLe hnorm hRegular5 hgen hcard (renameToChartVariables q)
      ((hqb.rename _).mono hgm) hζ
    rw [aeval_rename_to_chart_variables] at hGen10
    change aeval (fun l => S.w (ChartVariable.coord2 l)) (ρ i) = 0
    rw [← hqRho, aeval_specialise_option θ q (fun l => S.w (ChartVariable.coord2 l)), hThetaMap]
    exact hGen10
  have hRootBound6 : ∀ 𝒢 : Finset Z.K, Field.IsAdmissible8 (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : ArithmeticCore.V.RationalPoint2 Z.K F, Z.IsSpecialization 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, hFamilyMem4, hwAux5, hQLeAux⟩ :=
      S.exists_point_of_bounded hG 12 (by norm_num) hIterTwelveLe hnorm hRegular5 hgen hScale4 hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, hFamilyMem4, fun l => hwAux5 (ChartVariable.coord2 l), fun c => ?_⟩, hwAux5⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have hPsiAux12 :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w ChartVariable.doubleLowerThreshold) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [hPsiAux12, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨hThetaMem, hThetaAux5⟩ := hwAux5 ChartVariable.doubleLowerThreshold
    obtain ⟨hA3, hPApply⟩ := aeval_rat_mem_and_val_eq φ hQLeAux hThetaMem P
    exact ⟨hA3, hPApply.trans (by rw [hThetaAux5]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.params_bounds, S.sub, S.keep, S.etale, S.bounded,
    S.notExceptional, S.w, fun l => rfl, hThetaMap.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, hRhoEval2, hRootBound6⟩⟩

end Vojta

end ArithmeticResults.GeneratedCotangent2
