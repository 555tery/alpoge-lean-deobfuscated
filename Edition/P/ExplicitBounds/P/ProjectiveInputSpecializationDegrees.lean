/- Reading edition
Shows that specializing integer polynomial parameters never raises total degree, gives a
quadratic bound from forward growth steps, and uses these to verify the input hypothesis
for every admissible growth function.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.W.WittChartHomogenizationAndSections

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial MonicEquationData ArithmeticCore.V.Vojta
open PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

private lemma specialize_X_pow_mul {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c f := by
  simp [PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]

private lemma total_degree_specialize_monomial_le {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', PeriodBounds.QuotientAndDeterminantSizeBounds.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_X_pow_mul, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma totalDegree_specialize_le {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, PeriodBounds.QuotientAndDeterminantSizeBounds.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (total_degree_specialize_monomial_le c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma forward_step_quadratic_bound {a : ℕ} {G G' : ℕ → ℕ} (hG : ForwardStep a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hShiftSqLeG : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = baseGrowth a b := rfl
    _ ≤ G b := hG.1.2 b
  have hIdLe : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hShiftSqLeG b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hShiftSqLeG g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hIdLe 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem input_bound_of_specialization {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable (σ ⊕ ν) φ) ℤ}
    {num : PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ →
        MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryPresentationCondition 𝒜 (n * k) e den cof num)
        {c' : Option γ → WittVector p (PrimeFieldClosure p)}
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n} {R : Fin m → φ →
        CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n}
    {h : MvPolynomial σ (PrimeFieldClosure p)} (he : h.totalDegree ≤ e)
    (hValEq14 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (evalParamsAndVars c' x 𝒜.D).coeff 0 ≠ 0 → evalAtRoot c' x Θ 𝒜.W = 0 →
      (∀ f i, evalParamsAndVars c' x 𝒜.D * Z f i = evalAtRoot c' x Θ (𝒜.z f i)) →
      (∀ f, evalParamsAndVars c' x 𝒜.D * β f = evalAtRoot c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = leadingProduct (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ h) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i)
    (hResidueClosure : Construction6.renameCompatibility p (PrimeFieldClosure p) n)
    {R' : Fin m → φ → Construction6.TruncWittPoly (PrimeFieldClosure p) n (Option ζ)} {A' : Fin m →
        Construction6.TruncWittPoly (PrimeFieldClosure p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Option ζ) S)
        (y : CoordinateFamily p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Option σ) S)
        (y : CoordinateFamily p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S]
    (x : CoordinateFamily p (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable
        (σ ⊕ ν) φ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ) S)
    (h0 : (Construction6.wittEval p _ (x ∘ Sum.inl) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, Construction6.wittEval p _ (x ∘ Sum.inl) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c' den) * x (.inr
        l) =
      Construction6.wittEval p _ (x ∘ Sum.inl) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c' (num l))) :
    (∀ i, ev (PrimeFieldClosure p) _ x (PeriodBounds.QuotientAndDeterminantSizeBounds.scaledTrueSectionSum p _ n (R' i) -
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusVariable p _ n (.inl (.inr (.inr 0))) *
          PeriodBounds.QuotientAndDeterminantSizeBounds.combinedSectionSum p _ n (R'
          i)) = 0) ∧
    ev (PrimeFieldClosure p) _ x (Construction6.denominatorPower p _ n (β :=
        PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ)
        (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c' den) *
        wittFrobeniusSubstitution p _ _ (rename
                (fun s => Sum.inl (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.baseVariable2 s))
                    (PeriodBounds.QuotientAndDeterminantSizeBounds.homogenizeToDegree2 e h)) -
      ∑ i, Construction6.renameWittVariables p _ n Sum.inl (PeriodBounds.QuotientAndDeterminantSizeBounds.cofactorSection
          p _ n c' cof (A' i)) *
          PeriodBounds.QuotientAndDeterminantSizeBounds.scaledTrueSectionSum p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  simp only [PeriodBounds.QuotientAndDeterminantSizeBounds.witt_eval_specialize] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' g)
    with hSRel
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hcc
  have hden : IsUnit (evalParamsAndVars cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨targetValue, hInverse⟩ := hN.exists_left_inv
  have hTargetMulEqOne : targetValue * x (.inl (.inl none)) = 1 := hInverse
  set t : σ ⊕ ν → WittVector p S := fun l => targetValue * x (.inl (.inl (some l))) with htDef
  have hCoeffFactor : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hTargetMulEqOne
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -evalParamsAndVars cc t (𝒜.W.coeff 0) with hThetaDef2
  have hΘ : evalAtRoot cc t Θ 𝒜.W = 0 := by
    rw [evalAtRoot, 𝒜.monic.eq_X_add_C hW]
    simp [hThetaDef2]
  obtain ⟨hunit, hIdLe, hComponents⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hCoeffFactor ht hΘ
  obtain ⟨-, -, hD, hB, hUnitAux, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hComponentEq⟩ := (hComponents hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hComponentEq hIdLe hUnitAux
  obtain ⟨dInv, hDInvMul⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hQSpecAux⟩ := hValEq14 S t Θ (fun f => dInv * evalAtRoot cc t Θ (𝒜.β f))
    (fun f j => dInv * evalAtRoot cc t Θ (𝒜.z f j))
        (PeriodBounds.QuotientAndDeterminantSizeBounds.coeff_zero_ne_zero_of_isUnit2 hD) hΘ
    (fun f j => PeriodBounds.QuotientAndDeterminantSizeBounds.mul_inv_mul_cancel_of_eq_one hDInvMul _)
        (fun f => PeriodBounds.QuotientAndDeterminantSizeBounds.mul_inv_mul_cancel_of_eq_one hDInvMul _)
  have hQ : ∀ i f, q i = PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (dInv * evalAtRoot cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => dInv * evalAtRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, leadingProduct, PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_constant_coeff_apply2]
  have hRightCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f b)) * (dInv * evalAtRoot cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination dInv * hz f b j - x (.inr (some (f, b, j))) * hDInvMul
  have hEvalIndexed2 : ∀ i f b, ev (PrimeFieldClosure p) _ x (Construction6.renameWittVariables p _ n
      (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord b f) (R' i
      f)) =
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl
          (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f b))) ^ (n * k) *
        ev (PrimeFieldClosure p) _ (fun j => dInv * evalAtRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hResidueClosure _ (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord b f) _
        (PeriodBounds.QuotientAndDeterminantSizeBounds.coeff_zero_ne_zero_of_isUnit2 (hUnitAux f
        b)) (fun j => hRightCoordEq f b j)
  have hd : PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S dInv *
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalParamsAndVars cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, hDInvMul, map_one]
  have hEvalIndexed : ∀ i f b, ev (PrimeFieldClosure p) _ x (Construction6.renameWittVariables p _ n
      (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord b f) (R' i
      f)) *
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) =
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl
            (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f b))) ^ (n * k) *
          PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalParamsAndVars cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hEvalIndexed2, hQ i f, map_mul]
    linear_combination -(PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl
        (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f
        b))) ^ (n * k) *
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => dInv * evalAtRoot cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S
      (x (.inl (.inr (.inl (f, j))))) *
      ev (PrimeFieldClosure p) _ x (Construction6.renameWittVariables p _ n
          (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord b f) (R' i f))) *
        ∏ f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) =
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S
          (PeriodBounds.QuotientAndDeterminantSizeBounds.clearedWeightedSum (n * k) (x ∘ Sum.inl) (evalParamsAndVars
          cc t 𝒜.D)
          (fun f => evalAtRoot cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [PeriodBounds.QuotientAndDeterminantSizeBounds.clearedWeightedSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S
          (evalAtRoot cc t Θ (𝒜.β f')))
          * hEvalIndexed i f b
  have hBetaProdNeZero : ∏ f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S
      (evalAtRoot cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map
        (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S)).ne_zero
  have hMappedEq := congrArg (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S) hComponentEq
  have hMappedAuxEq := congrArg (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S) hIdLe
  simp only [map_mul, map_add, map_pow, map_prod] at hMappedEq hMappedAuxEq
  have hEvalFour : ∀ i (j : Fin 4) b, ev (PrimeFieldClosure p) _ x
      (PeriodBounds.QuotientAndDeterminantSizeBounds.weightedSectionSum p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeFieldClosure p) _ x (Construction6.renameWittVariables p _ n
            (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord b f) (R' i f)) :=
            fun i j b => by
    simp only [PeriodBounds.QuotientAndDeterminantSizeBounds.weightedSectionSum, map_sum, map_mul,
        PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_coord hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, PeriodBounds.QuotientAndDeterminantSizeBounds.scaledTrueSectionSum,
      PeriodBounds.QuotientAndDeterminantSizeBounds.combinedSectionSum, map_mul, map_add,
      map_mul, hEvalFour, hEvalFour,
      PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_coord hn,
          PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_coord hn,
          PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_coord hn]
    refine (mul_left_inj' hBetaProdNeZero).1 ?_
    rw [zero_mul]
    linear_combination PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl
        (.inr (.inr 1)))) * hL i 2 true -
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 0)))) *
          PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inr
          none)) * hL i 2 true +
      q i * hMappedEq
  ·
    have hEvalAux : ev (PrimeFieldClosure p) _ x (Construction6.denominatorPower p _ n (β :=
        PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ
        φ) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c' den)) =
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) den) := by
      rw [Construction6.denominatorPower, map_pow, PeriodBounds.QuotientAndDeterminantSizeBounds.ev_witt_eval_coeff_zero hn Sum.inl,
          PeriodBounds.QuotientAndDeterminantSizeBounds.witt_eval_specialize]
      rfl
    have hLeftEval := PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_lift (K :=
        PrimeFieldClosure p) hn (fun l => t (.inl l)) h
    have hEvalFull : ev (PrimeFieldClosure p)
        (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable
            (σ ⊕ ν) φ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ => n) x
        (wittFrobeniusSubstitution p _ _ (rename
            (fun s => Sum.inl (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.baseVariable2 s))
                (PeriodBounds.QuotientAndDeterminantSizeBounds.homogenizeToDegree2 e h))) =
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ e * ∑ i,
            ev (PrimeFieldClosure p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_lift hn, aeval_rename,
        PeriodBounds.QuotientAndDeterminantSizeBounds.aeval_homogenize_to_degree he _
            (fun l => PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (t (.inl l))) (fun l => by
        change PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inl (some (.inl l))))) =
          PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) *
              PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← hLeftEval, hQSpecAux]
      rfl
    have hAv : ∀ i, ev (PrimeFieldClosure p) _ x (Construction6.renameWittVariables p _ n Sum.inl
        (PeriodBounds.QuotientAndDeterminantSizeBounds.cofactorSection
        p _ n c' cof (A' i))) =
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) cof) *
          (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hResidueClosure _ Sum.inl_injective).2.2.1, PeriodBounds.QuotientAndDeterminantSizeBounds.cofactorSection, map_mul, map_pow,
        PeriodBounds.QuotientAndDeterminantSizeBounds.ev_witt_eval_coeff_zero hn
            (fun a => a), (hResidueClosure _ PeriodBounds.QuotientAndDeterminantSizeBounds.chart_coord_injective).2.2.1,
        PeriodBounds.QuotientAndDeterminantSizeBounds.witt_eval_specialize,
        hA' i S ((x ∘ Sum.inl) ∘ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.baseVariable2)
            (fun l => t (.inl l)) (PeriodBounds.QuotientAndDeterminantSizeBounds.coeff_zero_ne_zero_of_isUnit2 hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hEvalAux, hEvalFull, map_sum]
    simp only [map_mul, hAv, PeriodBounds.QuotientAndDeterminantSizeBounds.scaledTrueSectionSum,
        PeriodBounds.QuotientAndDeterminantSizeBounds.ev_frobenius_coord hn, hEvalFour]
    refine (mul_left_inj' hBetaProdNeZero).1 ?_
    rw [zero_mul]
    have hs : (∑ i, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) cof) *
          (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeFieldClosure p) _
              (fun l => t (.inl l)) (A i)) *
                  (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PrimeFieldClosure p) _ x (Construction6.renameWittVariables p _ n
                (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord true f) (R' i f))))
                *
          ∏ f, PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) =
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘
            Sum.inl) cof) * PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p
            n S (x (.inl (.inl none))) ^ (n * k) *
          PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1)))) *
              PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S
              (PeriodBounds.QuotientAndDeterminantSizeBounds.clearedWeightedSum (n * k) (x ∘ Sum.inl)
            (evalParamsAndVars cc t 𝒜.D) (fun f => evalAtRoot cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S
          (evalParamsAndVars cS (x ∘ Sum.inl) cof) *
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ (n *
            k) * ev (PrimeFieldClosure p) _
            (fun l => t (.inl l)) (A i) *
        PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i) * hMappedAuxEq - hs

theorem ForwardStepInputs.input2 : holdsAfterForwardStep degreeOnePeriodInput := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hAuxInput _
    p _ c' c hc hExists3 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, hConstructionAux, hValEq14⟩ := hExists3
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (forward_step_quadratic_bound hG (by omega) (by omega)).trans hk''
  have hResidueClosure : Construction6.renameCompatibility p (PrimeFieldClosure p) n :=
      WittRegularity.witt_reindex_properties p (PrimeFieldClosure p) n
  have hClear : Construction6.homogenizationExists p (PrimeFieldClosure p) n := WittRegularity.clear p (PrimeFieldClosure p) n
  choose R' hR' using fun i f => hClear (ζ := ζ) k (R i f) hn ((hConstructionAux i).2 f)
  choose A' hA' using fun i => hClear (ζ := σ) k (A i) hn (hConstructionAux i).1
  have key := input_bound_of_specialization hn hW hP hc he hValEq14 hResidueClosure
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hGNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hIndexedRelation : ∀ i f b, Construction6.renameWittVariables p _ n
      (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hResidueClosure _ (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' i f).1)
  have hFourRelationMem : ∀ i j b, PeriodBounds.QuotientAndDeterminantSizeBounds.weightedSectionSum p
      (PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost
        (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coord_mem_unit_weight hn _) (hIndexedRelation i f b)
  have hTrueRelation : ∀ i f, Construction6.renameWittVariables p _ n
      (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hResidueClosure _ (PeriodBounds.QuotientAndDeterminantSizeBounds.sectionCoord_injective true f)).1 τ _ _
        (PeriodBounds.QuotientAndDeterminantSizeBounds.weightAtMost_of_exactWeight_and_le (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => PeriodBounds.QuotientAndDeterminantSizeBounds.scaledTrueSectionSum p _ n (R' i), fun i =>
          PeriodBounds.QuotientAndDeterminantSizeBounds.combinedSectionSum p _ n (R' i),
    fun i => PeriodBounds.QuotientAndDeterminantSizeBounds.cofactorSection p _ n c' cof (A' i),
        PeriodBounds.QuotientAndDeterminantSizeBounds.homogenizeToDegree2 e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    PeriodBounds.QuotientAndDeterminantSizeBounds.homogenizeWith_ne_zero he h0,
        PeriodBounds.QuotientAndDeterminantSizeBounds.is_homogeneous_homogenize_to_degree he,
    PeriodBounds.QuotientAndDeterminantSizeBounds.chart_vanishing_of_algClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (mul_mem_weightAtMost
        (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coord_mem_weightAtMost hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le
          (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coord_mem_weightAtMost hn τ _) (hτ f).2.1)
          (hTrueRelation i f))) (le_of_eq ?_)
    ring
  · exact PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (mul_mem_weightAtMost
      (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coord_mem_unit_weight hn _) (hFourRelationMem i 2
      true)) (by linarith)
  · exact add_mem (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (hFourRelationMem i 3 false) (by linarith))
      (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (mul_mem_weightAtMost
          (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coord_mem_unit_weight hn _) (hFourRelationMem i 2
          true)) (by linarith))
  · refine PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (mul_mem_weightAtMost
      (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coeff_zero_weight_le_degree hn _)
      ((hResidueClosure _ PeriodBounds.QuotientAndDeterminantSizeBounds.chart_coord_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hA' i).1))) ?_
    have : ((PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (totalDegree_specialize_le c' cof).trans hAuxInput.1
    linarith
  · exact PeriodBounds.QuotientAndDeterminantSizeBounds.chart_vanishing_of_algClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ArithBounds.ProjectiveEstimates.OrderedLevels
