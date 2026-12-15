/- Reading edition
Combines coordinate specialization, lifting of simple roots and degree bounds to show that
the zeroth Witt coefficient of the leading product annihilates the reduced remainder.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def zeroCoord2 (l : ι) : CoordIndex (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem zeroCoord_val (l : ι) : (zeroCoord2 l).1 = (l, 0) := rfl

private theorem weight_at_most_mono21 {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => 2) K 1 γ ≤ weightAtMost p _ K 1 γ' := fun _ hQ =>
  (mem_weightAtMost_iff (p := p)).2 fun a ha => ((mem_weightAtMost_iff (p := p)).1 hQ a ha).trans h

private theorem mul_mem_span_mul_weightAtMost {S : Set (JetCoeffIndex K 2 ι)} {Q A : JetCoeffIndex K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ weightAtMost p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * weightAtMost p _ K 1 b) :
    Q * A ∈ Submodule.span K S * weightAtMost p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (weight_at_most_mono21 (by linarith) (mul_mem_weightAtMost hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem weighted_coeff_span_mono {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    relationIdealSpan p K ρ b ≤ relationIdealSpan p K ρ b' :=
  mul_le_mul' le_rfl (weight_at_most_mono21 (by exact_mod_cast h))

private theorem map_coeff_zero_eq_aeval {S : Type} [CommRing S] [Algebra K S]
    (χ : JetCoeffIndex K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((wittEvalPoly p K f).coeff 0) = aeval (fun l => χ (X (zeroCoord2 l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (wittVariables p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [wittVariables, zeroCoord2]

private theorem witt_eval_mul_coeff_zero (f f' : MvPolynomial ι ℤ) :
    (wittEvalPoly p K (f * f')).coeff 0 =
      (wittEvalPoly p K f).coeff 0 * (wittEvalPoly p K f').coeff 0 := by
  have h := map_coeff_zero_eq_aeval (p := p) (AlgHom.id K (JetCoeffIndex K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem ev_eq_zero_of_mem_weighted_coeff_span (hComp : wittEvalProperties) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : CoordinateFamily p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : JetCoeffIndex K 2 ι} (hA : A ∈ relationIdealSpan p K ρ b) : ev K _ x A = 0 := by
  rw [relationIdealSpan] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem coeff_zero_mem_weightAtMost (hComp : wittEvalProperties) [CharP K p] (f : MvPolynomial ι ℤ) :
    (wittEvalPoly p K f).coeff 0 ∈ weightAtMost p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem coeff_zero_pow_mem_weightAtMost (hComp : wittEvalProperties) [CharP K p] (f : MvPolynomial ι ℤ) :
    wittEvalZeroPow p K f ∈ weightAtMost p _ K 1 f.totalDegree := by
  have h := pow_mem_weight_le (coeff_zero_mem_weightAtMost hComp (K := K) f) p
  rw [wittEvalZeroPow]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (ξ : CoordIndex (fun _ : ι => 2) → K)

private def parameterEval : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (zeroCoord2 t.1)).toRingHom

private def specializedCoordPoly (v : CoordIndex (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (parameterEval 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def specializedCoordIdeal : Ideal (JetCoeffIndex K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (specializedCoordPoly 𝒟 ξ v))

private def partialSpecialization3 : JetCoeffIndex K 2 ι →ₐ[K] JetCoeffIndex K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem freezeVariables_X (v : CoordIndex (fun _ : ι => 2)) :
    partialSpecialization3 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem quotient_mk_freezeVariables (f : JetCoeffIndex K 2 ι) :
    Ideal.Quotient.mk (specializedCoordIdeal 𝒟 ξ) (partialSpecialization3 𝒟 ξ f) = Ideal.Quotient.mk (specializedCoordIdeal 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (specializedCoordIdeal 𝒟 ξ)).comp (partialSpecialization3 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (specializedCoordIdeal 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases hWitness : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [freezeVariables_X, hWitness]
    · simp only [AlgHom.comp_apply, freezeVariables_X, hWitness, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [specializedCoordPoly, hWitness]
  exact AlgHom.congr_fun h f

private theorem eval_partial_specialization2 (f : JetCoeffIndex K 2 ι) : eval ξ (partialSpecialization3 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (partialSpecialization3 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases hWitness : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [freezeVariables_X, hWitness]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem freeze_coeff_zero_specialized_eval (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    partialSpecialization3 𝒟 ξ ((wittEvalPoly p K (evalNested (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (zeroCoord2 l.1)) (q.map (parameterEval 𝒟 ξ)) := by
  rw [map_coeff_zero_eq_aeval, evalNested, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [freezeVariables_X, parameterEval, zeroCoord_val]
  · simp [freezeVariables_X, zeroCoord_val, l.2]

private theorem specializedCoordPoly_zeroCoord (l : {l // l ∉ 𝒟.T}) :
    specializedCoordPoly 𝒟 ξ (zeroCoord2 l.1) = (𝒟.ν l).map (parameterEval 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem specializedCoordPoly_of_frozen {v : CoordIndex (fun _ : ι => 2)} (hWitness : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    specializedCoordPoly 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right hWitness

private theorem freeze_jacobian_eq_prod_derivatives [Fintype ι] :
    partialSpecialization3 𝒟 ξ ((wittEvalPoly p K 𝒟.derivativeProduct).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (specializedCoordPoly 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : partialSpecialization3 𝒟 ξ ((wittEvalPoly p K
      (evalNested (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (zeroCoord2 l.1))
        (Polynomial.derivative (specializedCoordPoly 𝒟 ξ (zeroCoord2 l.1))) := by
    rw [freeze_coeff_zero_specialized_eval, specializedCoordPoly_zeroCoord, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => zeroCoord2 l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [map_coeff_zero_eq_aeval, AlgebraicPresentation.derivativeProduct, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (map_coeff_zero_eq_aeval _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (specializedCoordPoly 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hWitness => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine hWitness (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [specializedCoordPoly_of_frozen 𝒟 ξ hv']

private def wittFamilyOfTwoCoords (y : CoordIndex (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem exists_witt_solution_of_simple_roots (hRoot : henselLiftStatement) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, parameterEval 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : CoordIndex (fun _ : ι => 2) → K)
    (hy : ∀ v, (specializedCoordPoly 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (specializedCoordPoly 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : CoordinateFamily p ι K, IsCommonZero2 (Set.range 𝒟.rel) x ∧
      ∀ v : CoordIndex (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have hyEq5 (v : CoordIndex (fun _ : ι => 2)) (hWitness : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [specializedCoordPoly_of_frozen 𝒟 ξ hWitness, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => wittFamilyOfTwoCoords y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = parameterEval 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := hyEq5 (zeroCoord2 t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, parameterEval, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (parameterEval 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have hRoot5 (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (zeroCoord2 l.1) := by
    have hWitness := hy (zeroCoord2 l.1)
    rw [specializedCoordPoly_zeroCoord] at hWitness
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact hWitness.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact hWitness.2
  choose Y hY hYNonneg using hRoot5
  let x : CoordinateFamily p ι K := fun l => if h : l ∈ 𝒟.T then wittFamilyOfTwoCoords y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [AlgebraicPresentation.rel, evalNested, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ hWitness
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, wittFamilyOfTwoCoords, hj']
    · obtain rfl : j = 0 := hWitness.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact hYNonneg ⟨l, hl⟩

end Local

private theorem degreeOf_aeval_le_mul {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem bounded_mono173 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem presentation_bounds_mono2 [Fintype ι] [DecidableEq ι] {𝒟 : AlgebraicPresentation ι} {g g' : ℕ} (h : g ≤ g')
    (hNormalize : 𝒟.Bounds19 g) : 𝒟.Bounds19 g' where
  card_le := hNormalize.card_le.trans h
  bounded l := ⟨(hNormalize.bounded l).1.trans h, fun k => bounded_mono173 h ((hNormalize.bounded l).2 k)⟩
  pos := hNormalize.pos
  normalization2 := bounded_mono173 h hNormalize.normalization2
  normalizedBound := hNormalize.normalizedBound
  normalizedSpec := hNormalize.normalizedSpec

private theorem composite_growth_bounds_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, hPowLe⟩, CanMatch⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hPowLe b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have hcFour : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (hPowLe _)
  have hIterate2 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := hIterate2.trans (CanMatch g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem lead_coeff_zero_mul_remainder_eq_zero (hComp : wittEvalProperties) (hRoot : henselLiftStatement)
    (hFiniteDegreeSteps : nullstellensatzSimpleRoots) (hLatticeCoordBound : reducedRemainderZero) [Fintype ι] [DecidableEq ι] {𝒟 : AlgebraicPresentation ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (hJac : 𝒟.derivativeProduct ∣ 𝒟.E)
    {A' r c : JetCoeffIndex K 2 ι}
    {N : Submodule K (JetCoeffIndex K 2 ι)}
    (hBase4 : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (hEvalZero : ∀ x : CoordinateFamily p ι K, isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (hIndexWeightEq : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (wittEvalZeroPow p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (wittEvalPoly p K (𝒟.rel l)).coeff 0) * N) :
    (wittEvalPoly p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((wittEvalPoly p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : parameterEval 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have hXi : aeval (R := K) ξ ((wittEvalPoly p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [map_coeff_zero_eq_aeval, AlgebraicPresentation.lead, map_prod] at hXi
    have h' := Finset.prod_ne_zero_iff.1 hXi l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [parameterEval, aeval_X]
    rfl
  set I := specializedCoordIdeal 𝒟 ξ
  have hNonzero (v : CoordIndex (fun _ : ι => 2)) : specializedCoordPoly 𝒟 ξ v ≠ 0 := by
    by_cases hWitness : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = zeroCoord2 l.1 :=
        ⟨⟨v.1.1, hWitness.1⟩, Subtype.ext (Prod.ext rfl hWitness.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [specializedCoordPoly_zeroCoord, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [specializedCoordPoly_of_frozen 𝒟 ξ hWitness]
      exact Polynomial.X_sub_C_ne_zero _
  have hVanish27 (y : CoordIndex (fun _ : ι => 2) → K)
      (hy : ∀ v, (specializedCoordPoly 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (specializedCoordPoly 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (wittEvalZeroPow p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := exists_witt_solution_of_simple_roots 𝒟 ξ hRoot hlead y hy
    have hE : eval y (wittEvalZeroPow p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, wittEvalZeroPow, map_pow]
      congr 1
      have h₁ := map_coeff_zero_eq_aeval (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := map_coeff_zero_eq_aeval (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} hWitness hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := hBase4 l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 hWitness
      omega
    rw [map_mul, hE, hA]
    by_cases hENonneg : (aeval x 𝒟.E).coeff 0 = 0
    · rw [hENonneg, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [hEvalZero x ⟨hx0, hENonneg⟩, mul_zero]
  have hSR := hFiniteDegreeSteps K _ (specializedCoordPoly 𝒟 ξ) (wittEvalZeroPow p K 𝒟.E * A') hNonzero hVanish27
  have hIndexJ : Ideal.Quotient.mk I ((wittEvalPoly p K 𝒟.derivativeProduct).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (wittEvalZeroPow p K 𝒟.E * A') = 0 := by
    rw [← quotient_mk_freezeVariables, freeze_jacobian_eq_prod_derivatives, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := hJac
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : wittEvalZeroPow p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (wittEvalPoly p K 𝒟.derivativeProduct).coeff 0
    set b := (wittEvalPoly p K d).coeff 0
    have hFrob : wittEvalZeroPow p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [wittEvalZeroPow, hd, witt_eval_mul_coeff_zero, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, hFrob, h, map_mul, map_mul, map_pow, ← hFrob, hIndexJ, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (wittEvalPoly p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← quotient_mk_freezeVariables, Ideal.Quotient.eq_zero_iff_mem]
    have h := freeze_coeff_zero_specialized_eval (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← specializedCoordPoly_zeroCoord] at h
    change partialSpecialization3 𝒟 ξ ((wittEvalPoly p K (evalNested _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have hSpan : Submodule.span K (Set.range fun l => (wittEvalPoly p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have hrMem3 : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (hSpan hr)
    rwa [sub_sub_cancel] at h
  have hfr : partialSpecialization3 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, quotient_mk_freezeVariables, Ideal.Quotient.eq_zero_iff_mem]
    exact hrMem3
  have hReductionBound (v : CoordIndex (fun _ : ι => 2)) :
      (partialSpecialization3 𝒟 ξ r).degreeOf v < (specializedCoordPoly 𝒟 ξ v).natDegree := by
    have hle := degreeOf_aeval_le_mul (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases hWitness : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left hWitness, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = zeroCoord2 l.1 :=
          ⟨⟨v.1.1, hWitness.1⟩, Subtype.ext (Prod.ext rfl hWitness.2)⟩
        rw [specializedCoordPoly_zeroCoord, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (hIndexWeightEq l)
      · rw [ite_eq_right hWitness, zero_mul] at hle
        rw [specializedCoordPoly_of_frozen 𝒟 ξ hWitness, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have hZeroTerm := hLatticeCoordBound K _ (specializedCoordPoly 𝒟 ξ) (partialSpecialization3 𝒟 ξ r) hfr hReductionBound
  rw [← eval_partial_specialization2 𝒟 ξ r, hZeroTerm, map_zero, mul_zero]

theorem normal_form_reduction_of_root_lifting : WittNullstellensatzOfReductions := by
  intro hComp hRoot hFiniteDegreeSteps hLatticeCoordBound G G' hLift2 hPeriod5 hAux10 hInitialColumn ι _ _ 𝒟 g hg
  obtain ⟨hsize, hExp⟩ := composite_growth_bounds_le_lift hLift2 g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, hExp, fun p _ K _ _ _ A hA hEvalZero => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases hENonneg : 𝒟.E = 0
  · have h : wittEvalZeroPow p K 𝒟.E = 0 := by simp [hENonneg, wittEvalZeroPow, wittEvalPoly, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, hgAux11⟩ := hPeriod5 ι 𝒟 g hg
  obtain ⟨A', hApproxSpec6, hApproxAux4, hA'⟩ := hAux10 ι 𝒟 g hg p K A hA
  have hDivEq2 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (wittEvalPoly p K f).coeff 0 ∈ weightAtMost p _ K 1 b :=
    weight_at_most_mono21 ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (coeff_zero_mem_weightAtMost hComp f)
  have hFrob (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      wittEvalZeroPow p K f ∈ weightAtMost p _ K 1 b :=
    weight_at_most_mono21 (by exact_mod_cast hf) (coeff_zero_pow_mem_weightAtMost hComp f)
  have hE := hFrob 𝒟.E hg.normalization2.1
  have hB : wittEvalZeroPow p K 𝒟.E ^ 3 * A' ∈ weightAtMost p _ K 1 g₁ :=
    weight_at_most_mono21 (le_of_eq (by push_cast [g₁]; ring)) (mul_mem_weightAtMost (pow_mem_weight_le hE 3) hApproxSpec6)
  obtain ⟨r, hNatDegLe, hr⟩ := hInitialColumn ι 𝒟 g₁ (presentation_bounds_mono2 (by omega) hg) p K _ hB
  have hEvalVanish (x : CoordinateFamily p ι K) (hx : isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := ev_eq_zero_of_mem_weighted_coeff_span hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, hEvalZero x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have hAux := lead_coeff_zero_mul_remainder_eq_zero hComp hRoot hFiniteDegreeSteps hLatticeCoordBound hg.pos hg.normalizedBound hApproxAux4
    hEvalVanish hNatDegLe hr
  have hLBound := hDivEq2 𝒟.lead hgAux11.1
  have hLUpper := hFrob 𝒟.lead hgAux11.1
  have h₁ : (wittEvalPoly p K 𝒟.lead).coeff 0 * (wittEvalZeroPow p K 𝒟.lead ^ g₁ *
      (wittEvalZeroPow p K 𝒟.E ^ 3 * A')) ∈ relationIdealSpan p K 𝒟.rel (G g₁ + G g) := by
    have h := mul_mem_span_mul_weightAtMost (b' := ((G g₁ + G g : ℕ) : ℝ)) hLBound (by push_cast; rfl) hr
    rw [mul_sub, hAux, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (wittEvalPoly p K 𝒟.lead).coeff 0 * wittEvalZeroPow p K 𝒟.lead ^ g₁ * wittEvalZeroPow p K 𝒟.E ^ 3 ∈
      weightAtMost p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    weight_at_most_mono21 (le_of_eq (by push_cast; ring)) (mul_mem_weightAtMost (mul_mem_weightAtMost hLBound (pow_mem_weight_le hLUpper g₁)) (pow_mem_weight_le hE 3))
  have h₂ := mul_mem_span_mul_weightAtMost (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (wittEvalPoly p K 𝒟.lead).coeff 0 * wittEvalZeroPow p K 𝒟.lead ^ g₁ * wittEvalZeroPow p K 𝒟.E ^ 3 *
      wittEvalZeroPow p K 𝒟.derivativeProduct ^ g * A ∈ relationIdealSpan p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (weighted_coeff_span_mono (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (weighted_coeff_span_mono 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.normalizedSpec
  obtain ⟨c₂, hc₂⟩ := hg.normalizedBound
  have hIndexWeightEq (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ hENonneg))
      (right_ne_zero_of_mul (h ▸ hENonneg))
    rw [← h] at h'
    have := hg.normalization2.1
    omega
  have hPowBound8 : (wittEvalPoly p K 𝒟.E).coeff 0 ^ (p - 1) ∈ weightAtMost p _ K 1 g := by
    refine weight_at_most_mono21 ?_ (pow_mem_weight_le (coeff_zero_mem_weightAtMost hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.normalization2.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (wittEvalPoly p K c₁).coeff 0 * (wittEvalPoly p K 𝒟.E).coeff 0 ^ (p - 1) *
      wittEvalZeroPow p K c₁ ^ g₁ * wittEvalZeroPow p K c₂ ^ g ∈ weightAtMost p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    weight_at_most_mono21 (le_of_eq (by push_cast; ring)) (mul_mem_weightAtMost (mul_mem_weightAtMost (mul_mem_weightAtMost
      (hDivEq2 c₁ (hIndexWeightEq _ _ hc₁)) hPowBound8) (pow_mem_weight_le (hFrob c₁ (hIndexWeightEq _ _ hc₁)) g₁))
      (pow_mem_weight_le (hFrob c₂ (hIndexWeightEq _ _ hc₂)) g))
  have hWithin : wittEvalZeroPow p K 𝒟.E = (wittEvalPoly p K 𝒟.lead).coeff 0 *
      ((wittEvalPoly p K c₁).coeff 0 * (wittEvalPoly p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← witt_eval_mul_coeff_zero, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, wittEvalZeroPow]
  have hESecond : wittEvalZeroPow p K 𝒟.E = wittEvalZeroPow p K 𝒟.lead * wittEvalZeroPow p K c₁ := by
    simp only [wittEvalZeroPow]
    rw [hc₁, witt_eval_mul_coeff_zero, mul_pow]
  have hEcThree : wittEvalZeroPow p K 𝒟.E = wittEvalZeroPow p K 𝒟.derivativeProduct * wittEvalZeroPow p K c₂ := by
    simp only [wittEvalZeroPow]
    rw [hc₂, witt_eval_mul_coeff_zero, mul_pow]
  have hsplit : wittEvalZeroPow p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((wittEvalPoly p K c₁).coeff 0 * (wittEvalPoly p K 𝒟.E).coeff 0 ^ (p - 1) *
        wittEvalZeroPow p K c₁ ^ g₁ * wittEvalZeroPow p K c₂ ^ g) *
      ((wittEvalPoly p K 𝒟.lead).coeff 0 * wittEvalZeroPow p K 𝒟.lead ^ g₁ * wittEvalZeroPow p K 𝒟.E ^ 3 *
        wittEvalZeroPow p K 𝒟.derivativeProduct ^ g * A) := by
    calc wittEvalZeroPow p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((wittEvalPoly p K 𝒟.lead).coeff 0 *
          ((wittEvalPoly p K c₁).coeff 0 * (wittEvalPoly p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (wittEvalZeroPow p K 𝒟.lead * wittEvalZeroPow p K c₁) ^ g₁ * wittEvalZeroPow p K 𝒟.E ^ 3 *
          (wittEvalZeroPow p K 𝒟.derivativeProduct * wittEvalZeroPow p K c₂) ^ g * A := by
          rw [← hWithin, ← hESecond, ← hEcThree]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact weighted_coeff_span_mono 𝒟.rel hsize (mul_mem_span_mul_weightAtMost hQ (by push_cast; rfl) h₃)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
