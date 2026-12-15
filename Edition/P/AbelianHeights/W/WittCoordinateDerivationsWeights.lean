/- Reading edition
Defines derivations on length-two Witt coordinate polynomials that kill Frobenius lifts.
Builds dual derivations from adjugates of the Jacobian of dependent equations and tracks
how they shift weighted degree filtrations.
-/

module
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittJetDerivations

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section CombinationSystem

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def wittZeroIndex (l : ι) : CoordIndex (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def wittOneIndex (l : ι) : CoordIndex (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def zeroCoordinateEmbedding : MvPolynomial ι ℤ →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (wittZeroIndex l)

def wittDerivation (l : ι) :
    Derivation (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
      (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :=
  pderiv (wittZeroIndex l) - (X (wittZeroIndex l) ^ (p - 1) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) •
    pderiv (wittOneIndex l)

theorem difference_chart_equations_coeff_zero (V : JacobianPresentation ι) (i : V.dependent) :
    (V.differenceChartEquations p i).coeff 0 = zeroCoordinateEmbedding p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))).comp
      (aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p))).toRingHom = zeroCoordinateEmbedding p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [zeroCoordinateEmbedding, wittZeroIndex, wittVariables]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem liftToZeroCoordinates_inj {l m : ι} : wittZeroIndex m = wittZeroIndex l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.1) h
    simpa [wittZeroIndex] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem firstWittCoeffFn_inj {l m : ι} : wittOneIndex m = wittOneIndex l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.1) h
    simpa [wittOneIndex] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem firstWittCoeffFn_ne_zeroCoordinate (l m : ι) : wittOneIndex m ≠ wittZeroIndex l := by
  intro h
  have := congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.2) h
  simp [wittZeroIndex, wittOneIndex] at this

def integralWittDerivation (l : ι) :
    Derivation ℤ (CoordPolynomial ℤ (fun _ : ι => 2)) (CoordPolynomial ℤ (fun _ : ι => 2)) :=
  pderiv (wittZeroIndex l) - (X (wittZeroIndex l) ^ (p - 1) : CoordPolynomial ℤ (fun _ : ι => 2)) • pderiv (wittOneIndex l)

omit [DecidableEq ι] in
theorem wittVariables_map_cast (l : ι) :
    wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)))
        (wittVariables p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold wittVariables
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem map_aeval_int14 {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem differenceChartEquations_eq_map (V : JacobianPresentation ι) (i : V.dependent) :
    V.differenceChartEquations p i = WittVector.map (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)))
      (aeval (wittVariables p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold JacobianPresentation.differenceChartEquations
  rw [map_aeval_int14]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (wittVariables_map_cast p))

theorem ghost_component_one_eq {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem integralWittDerivation_ghost_one (l m : ι) :
    integralWittDerivation p l (X (wittZeroIndex m) ^ p + (p : CoordPolynomial ℤ (fun _ : ι => 2)) * X (wittOneIndex m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [integralWittDerivation, Derivation.leibniz_pow, pderiv_X, firstWittCoeffFn_ne_zeroCoordinate]
    ring
  · simp [integralWittDerivation, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, liftToZeroCoordinates_inj, h,
      firstWittCoeffFn_ne_zeroCoordinate]
    intro hmn
    exact absurd (firstWittCoeffFn_inj.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem integralWittDerivation_aeval_ghost (l : ι) (f : MvPolynomial ι ℤ) :
    integralWittDerivation p l (aeval (fun m => X (wittZeroIndex m) ^ p +
      (p : CoordPolynomial ℤ (fun _ : ι => 2)) * X (wittOneIndex m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, integralWittDerivation_ghost_one]
    simp

omit [DecidableEq ι] in
theorem integralWittDerivation_coeff_one (l : ι) (f : MvPolynomial ι ℤ) :
    integralWittDerivation p l ((aeval (wittVariables p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (wittVariables p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        integralWittDerivation p l ((aeval (wittVariables p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (wittVariables p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (wittZeroIndex m) ^ p +
      (p : CoordPolynomial ℤ (fun _ : ι => 2)) * X (wittOneIndex m)) f := by
    rw [map_aeval_int14]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [ghost_component_one_eq]
    unfold wittVariables
    rw [WittVector.coeff_mk]
    simp [wittZeroIndex, wittOneIndex]
  rw [ghost_component_one_eq] at hg
  have h0 := congrArg (integralWittDerivation p l) hg
  rw [integralWittDerivation_aeval_ghost, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : CoordPolynomial ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : CoordPolynomial ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * integralWittDerivation p l (w.coeff 0) +
      integralWittDerivation p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem wittDerivation_map_cast (l : ι) (c : CoordPolynomial ℤ (fun _ : ι => 2)) :
    wittDerivation p l (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) c) =
      MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) (integralWittDerivation p l c) := by
  simp [wittDerivation, integralWittDerivation, pderiv_map]

theorem wittDerivation_chart_coeff_one (V : JacobianPresentation ι) (i : V.dependent) (l : ι) :
    wittDerivation p l ((V.differenceChartEquations p i).coeff 1) =
      -((V.differenceChartEquations p i).coeff 0 ^ (p - 1) * wittDerivation p l ((V.differenceChartEquations p i).coeff 0)) := by
  rw [differenceChartEquations_eq_map, WittVector.map_coeff, WittVector.map_coeff, wittDerivation_map_cast, wittDerivation_map_cast,
    integralWittDerivation_coeff_one]
  simp

omit [DecidableEq ι] in
theorem zero_coord_injective : Function.Injective (wittZeroIndex (ι := ι)) := by
  intro a b h
  simpa [wittZeroIndex] using congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem zeroCoordinateEmbedding_eq_rename (f : MvPolynomial ι ℤ) :
    zeroCoordinateEmbedding p f = rename wittZeroIndex (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) f) := by
  have h : (zeroCoordinateEmbedding p : MvPolynomial ι ℤ →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) =
      (rename wittZeroIndex : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p) →ₐ[PrimeCoordinates.PrimeFieldClosure p]
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)).toRingHom.comp
                (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [zeroCoordinateEmbedding]
    · intro i
      simp [zeroCoordinateEmbedding]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem wittDerivation_embedding (l : ι) (f : MvPolynomial ι ℤ) :
    wittDerivation p l (zeroCoordinateEmbedding p f) = zeroCoordinateEmbedding p (pderiv l f) := by
  classical
  rw [zeroCoordinateEmbedding_eq_rename, zeroCoordinateEmbedding_eq_rename]
  simp only [wittDerivation, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename zero_coord_injective, pderiv_map]
  have h : pderiv (wittOneIndex l)
      (rename wittZeroIndex (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hWitness
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ hWitness)
    have := congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.2) hm
    simp [wittZeroIndex, wittOneIndex] at this
  rw [h, mul_zero, sub_zero]

theorem frobenius_lift_delta_eq_pow (V : JacobianPresentation ι) : V.frobeniusDelta p = zeroCoordinateEmbedding p V.Δ ^ p := by
  have h : (wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p))) =
      (frobenius (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) p).comp (zeroCoordinateEmbedding p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [zeroCoordinateEmbedding, wittZeroIndex, wittFrobeniusSubstitution, wittVariables, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem frobenius_lift_X7 (u : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) = X (wittZeroIndex u) ^ p := by
  simp [wittFrobeniusSubstitution, wittVariables, wittZeroIndex]

omit [DecidableEq ι] in
theorem eval_integerWittPoint_embedding (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) (zeroCoordinateEmbedding p f) =
      (eval z f : PrimeCoordinates.PrimeFieldClosure p) := by
  have h : (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z)).toRingHom.comp
      (zeroCoordinateEmbedding p) = (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, zeroCoordinateEmbedding, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem coord_weight_zero_coord (l : ι) : coordWeight p (wittZeroIndex l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, wittZeroIndex]
  field_simp
  ring

omit [DecidableEq ι] in
theorem coordWeight_first (l : ι) : coordWeight p (wittOneIndex l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, wittOneIndex]
  field_simp

omit [DecidableEq ι] in
theorem embedding_mem_weightAtMost {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    zeroCoordinateEmbedding p f ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [zeroCoordinateEmbedding_eq_rename, mem_weightAtMost_iff]
  intro a ha
  rw [support_rename_of_injective zero_coord_injective] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have hDegree := le_totalDegree (support_map_subset _ _ hm)
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (wittZeroIndex l).1.1 * coordWeight p (wittZeroIndex l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [coord_weight_zero_coord, nsmul_eq_mul]
        have h1 : ω (wittZeroIndex l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (wittZeroIndex l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hDegree) hp.le

omit [DecidableEq ι] in
theorem weight_at_most_mono28 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω γ) :
    F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem monomial_mem_weightAtMost2 {ω : ι → ℝ} {γ : ℝ} (s : WittMultiIndex (fun _ : ι => 2))
    (c : PrimeCoordinates.PrimeFieldClosure p) (h : indexWeight p ω s ≤ γ) :
    monomial s c ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem X_mem_weight_at_most5 {ω : ι → ℝ} (v : CoordIndex (fun _ : ι => 2)) :
    (X v : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (ω v.1.1 * coordWeight p v) :=
  monomial_mem_weightAtMost2 p _ _ (by simp [indexWeight, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem pderiv_mem_weightAtMost {ω : ι → ℝ} (v : CoordIndex (fun _ : ι => 2))
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω d) :
    pderiv v F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (d - ω v.1.1 * coordWeight p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases hZero39 : s v = 0
  · simp [hZero39]
  · apply monomial_mem_weightAtMost2
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 hZero39
    have h2 := multiIndexWeight_add (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : indexWeight p ω (Finsupp.single v 1) = ω v.1.1 * coordWeight p v := by
      simp [indexWeight, Finsupp.weight_single]
    have h4 := mem_weightAtMost_iff.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem wittDerivation_mem_weightAtMost {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω d) :
    wittDerivation p l F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [wittDerivation, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine weight_at_most_mono28 p ?_ (pderiv_mem_weightAtMost p (wittZeroIndex l) hF)
    have : 0 ≤ ω (wittZeroIndex l).1.1 * coordWeight p (wittZeroIndex l) :=
      mul_nonneg (hω l) (coord_weight_pos (p := p) _).le
    linarith
  · have h := mul_mem_weightAtMost (pow_mem_weight_le (X_mem_weight_at_most5 p (ω := ω) (wittZeroIndex l)) (p - 1))
      (pderiv_mem_weightAtMost p (wittOneIndex l) hF)
    refine weight_at_most_mono28 p ?_ h
    rw [coord_weight_zero_coord, coordWeight_first, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (wittZeroIndex l).1.1 = ω l := rfl
    have hAtZero : ω (wittOneIndex l).1.1 = ω l := rfl
    rw [h0, hAtZero]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem pow_frobenius_mem_weightAtMost {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (wittZeroIndex u) ^ p) ^ a ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine weight_at_most_mono28 p ?_ (pow_mem_weight_le (pow_mem_weight_le (X_mem_weight_at_most5 p (ω := ω) (wittZeroIndex u)) p) a)
  rw [coord_weight_zero_coord]
  have h0 : ω (wittZeroIndex u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end CombinationSystem

section Auxiliary51

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : JacobianPresentation ι)

def dependentJacobian2 : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def discriminantCofactor : MvPolynomial ι ℤ := Classical.choose V.dvd2

def scaledAdjugateEntry (l i : V.dependent) : MvPolynomial ι ℤ :=
  discriminantCofactor V * (dependentJacobian2 V).adjugate l i

theorem adjugate_pderiv_sum (i j : V.dependent) :
    ∑ l, scaledAdjugateEntry V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.dvd2
  have hm : ∑ l, (dependentJacobian2 V).adjugate l i * dependentJacobian2 V j l =
      ((dependentJacobian2 V) * (dependentJacobian2 V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, scaledAdjugateEntry V l i * pderiv (l : ι) (V.eqn j) =
      discriminantCofactor V * ∑ l, (dependentJacobian2 V).adjugate l i * dependentJacobian2 V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [scaledAdjugateEntry, dependentJacobian2, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def dualDerivation4 [Fintype V.dependent] (i : V.dependent) :
    Derivation (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
      (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :=
  ∑ l, zeroCoordinateEmbedding p (scaledAdjugateEntry V l i) • wittDerivation p (l : ι)

theorem sum_derivation_apply12 {s : Finset V.dependent}
    (f : V.dependent → Derivation (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
      (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))) (x : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem dualDerivation_coeff_zero [Fintype V.dependent] (i j : V.dependent) :
    dualDerivation4 p V i ((V.differenceChartEquations p j).coeff 0) = if i = j then zeroCoordinateEmbedding p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [dualDerivation4, sum_derivation_apply12, difference_chart_equations_coeff_zero]
  simp_rw [Derivation.smul_apply, wittDerivation_embedding, smul_eq_mul, ← map_mul, ← map_sum,
    adjugate_pderiv_sum, apply_ite (zeroCoordinateEmbedding p), map_zero]

theorem dualDerivation_coeff_one [Fintype V.dependent] (i j : V.dependent) :
    dualDerivation4 p V i ((V.differenceChartEquations p j).coeff 1) =
      if i = j then -((V.differenceChartEquations p j).coeff 0 ^ (p - 1) * zeroCoordinateEmbedding p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := dualDerivation_coeff_zero p V i j
  rw [dualDerivation4, sum_derivation_apply12] at h0 ⊢
  simp_rw [Derivation.smul_apply, wittDerivation_chart_coeff_one, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.differenceChartEquations p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem dualDerivation_mem_weightAtMost [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (scaledAdjugateEntry V l i).totalDegree ≤ e) {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω d) :
    dualDerivation4 p V i F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [dualDerivation4, sum_derivation_apply12]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine weight_at_most_mono28 p ?_ (mul_mem_weightAtMost (embedding_mem_weightAtMost p hω (scaledAdjugateEntry V l i))
    (wittDerivation_mem_weightAtMost p (fun l => (hω l).1) (l : ι) hF))
  have : ((scaledAdjugateEntry V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end Auxiliary51

end ArithmeticCore.AbelianHeights2.WittJetDerivations
