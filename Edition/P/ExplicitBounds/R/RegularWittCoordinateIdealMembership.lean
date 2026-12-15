/- Reading edition
Freezes selected Witt coordinates, proves the resulting Jacobian is nonsingular and
obtains ideal membership for vanishing polynomials after multiplication by a nonvanishing
factor.
-/

import P.ExplicitBounds.G.GenericWittLiftingReductionCriteria
import P.ExplicitBounds.W.WeightedWittPerturbationIdeals

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.Vojta
open ProjectiveEstimates.OrderedLevels.genericRelationPerturbationLifting

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def frozenCoordinateEquation (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : CoordinateFamily p ι Ω)
    (v : CoordIndex fun _ : ι => m + 1) : MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (wittCoordValue (m := m) x v)
  else specializeWittCoords T x (wittComponentPolynomial (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem eval_freeze_eq_witt_coordinate_eval (T : Finset ι) (x : CoordinateFamily p ι Ω) (q : Construction6.TruncWittPoly K
    (m + 1) ι) :
    eval (wittCoordValue x) (specializeWittCoords T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [specializeWittCoords, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [specializeWittCoords, ev, aeval_X]
    split_ifs <;> simp [wittCoordValue]

omit [Fact p.Prime] in
private theorem freeze_coordinate_X (T : Finset ι) (x : CoordinateFamily p ι Ω) (u : CoordIndex fun _ : ι => m + 1) :
    specializeWittCoords (K := K) T x (X u) = if u.1.1 ∈ T then C (wittCoordValue x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem pderiv_freeze_of_mem (T : Finset ι) (x : CoordinateFamily p ι Ω)
    (q : Construction6.TruncWittPoly K (m + 1) ι) {w : CoordIndex fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (specializeWittCoords T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [specializeWittCoords, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, freeze_coordinate_X]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem pderiv_freeze_of_not_mem (T : Finset ι) (x : CoordinateFamily p ι Ω)
    (q : Construction6.TruncWittPoly K (m + 1) ι) {w : CoordIndex fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (specializeWittCoords T x q) = specializeWittCoords T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [specializeWittCoords, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, freeze_coordinate_X]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem witt_eval_coeff_congr2 {S : Type} [CommRing S] [Algebra K S] {y y' : CoordinateFamily p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (Construction6.wittEval p K y F).coeff j = (Construction6.wittEval p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (Construction6.wittEval p K y F) =
      WittVector.truncate (j + 1) (Construction6.wittEval p K y' F) := by
    simp only [Construction6.wittEval, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem pderiv_higher_coordinate_eq_zero (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : CoordIndex fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (wittComponentPolynomial (m := m) ρ i j) = 0 := by
  classical
  set ψ : Construction6.TruncWittPoly K (m + 1) ι →ₐ[K] Construction6.TruncWittPoly K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (wittComponentPolynomial (m := m) ρ i j) = wittComponentPolynomial (m := m) ρ i j := by
    have e1 : ψ (wittComponentPolynomial (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (Construction6.wittEval p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (Construction6.wittEval p K (wittVariables p
        (fun _ : ι => m + 1) K) (ρ i)) =
        Construction6.wittEval p K
            (fun l => WittVector.map ψ.toRingHom (wittVariables p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [Construction6.wittEval, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, wittComponentPolynomial]
    refine witt_eval_coeff_congr2 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [wittVariables, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : CoordIndex (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem frozen_jacobian_det_ne_zero [CharP K p] [Fintype ι] [Fintype (CoordIndex fun _ : ι => m + 1)]
    [DecidableEq (CoordIndex fun _ : ι => m + 1)] (hWittEstimate : WittComponentDiagonalDerivative)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : CoordinateFamily p ι Ω)
    (hRegularSystem2 : IsRegularSystemAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : CoordIndex (fun _ : ι => m + 1) =>
      eval (wittCoordValue x) (pderiv w (frozenCoordinateEquation T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (CoordIndex fun _ : ι => m + 1) =>
    eval (wittCoordValue x) (pderiv w (frozenCoordinateEquation T ρ x v)) with hM
  have hCharP : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (CoordIndex fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w hWitness
    simp [hM, frozenCoordinateEquation, hWitness, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (CoordIndex fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (wittComponentPolynomial (m := m) ρ v.1.1 v.1.2)) := by
    intro v w hWitness
    simp only [hM, Matrix.of_apply, frozenCoordinateEquation, ite_eq_right hWitness]
    split_ifs with hw
    · rw [pderiv_freeze_of_mem T x _ hw, map_zero]
    · rw [pderiv_freeze_of_not_mem T x _ hw, eval_freeze_eq_witt_coordinate_eval]
  let b : (CoordIndex fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have hCoordLe : ∀ v : (CoordIndex fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases hWitness : v.1.1 ∈ T
    · rw [hT v w hWitness, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w hWitness]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right hWitness, ite_eq_right hw] at hvw
          have := hCoordLe v; have := hCoordLe w
          omega
        rw [pderiv_higher_coordinate_eq_zero ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let subMatrix : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have hDetNe : subMatrix.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := hRegularSystem2.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, subMatrix, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v hWitness
    have h1 := hCoordLe v
    have h2 := hCoordLe v₀
    simp only [b] at hWitness
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at hWitness ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have hWitness : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (hWitness v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (hWitness v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (subMatrix.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (hWitness v).1, ite_eq_right (hWitness w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (hWitness ⟨_, hvb⟩).2
      obtain rfl : j' = L := (hWitness ⟨_, hwb⟩).2
      exact hWittEstimate p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show subMatrix.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix subMatrix from rfl,
      ← RingHom.map_det]
    exact fun h => hDetNe ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem exists_nonvanishing_mul_mem_ideal [CharP K p] [Fintype ι] (hWittEstimate : WittComponentDiagonalDerivative)
    (hRegularityEstimate : IdealMembershipDescentOfInjectiveEval) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : CoordinateFamily p ι Ω)
    (hEvalZeroMod : ∀ i ∉ T, Construction6.coeffsAgreeBelow (m + 1) (Construction6.wittEval p K x (ρ i)) 0)
    (hRegularSystem2 : IsRegularSystemAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : Construction6.TruncWittPoly K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : Construction6.TruncWittPoly K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (Construction6.wittEval p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := CoordIndex fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (Construction6.wittEval p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := exists_mul_mem_span_of_jacobian_det_ne_zero (frozenCoordinateEquation (m := m) T ρ x) (wittCoordValue x)
    (fun v => by
      unfold frozenCoordinateEquation
      split_ifs with h
      · simp
      · rw [eval_freeze_eq_witt_coordinate_eval, wittComponentPolynomial, ev_coeff_witt_variables_eq_coeff_eval x (ρ v.1.1) v.2]
        simpa using hEvalZeroMod v.1.1 h v.1.2 v.2)
    (frozen_jacobian_det_ne_zero hWittEstimate T ρ x hRegularSystem2)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (wittCoordValue (m := m) x v) else X v
  have hSigmaEval : ∀ q : Construction6.TruncWittPoly K (m + 1) ι, σ (specializeWittCoords T x q) =
      specializeWittCoords T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [specializeWittCoords, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [specializeWittCoords, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have hEvalSigma : ∀ q, eval (wittCoordValue x) (σ q) = eval (wittCoordValue x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine hRegularityEstimate p m K Ω ι T x hInj G f (σ s₀) (by rwa [hEvalSigma]) ?_
  have h1 := hmul (specializeWittCoords T x f) (by rw [eval_freeze_eq_witt_coordinate_eval, hf])
  have h2 : σ (s₀ * specializeWittCoords T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (frozenCoordinateEquation (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, hSigmaEval, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold frozenCoordinateEquation
  split_ifs with h
  · simp [σ, h]
  · rw [hSigmaEval]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem regular_witt_ideal_membership : ReductionToDerivativeAndIdealDescent := by
  intro hWittEstimate hRegularityEstimate hG p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J hEvalZeroMod hRegularSystem2 hInj hAux t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with hRhoBound2
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, Construction6.coeffsAgreeBelow (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', Construction6.wittEval, MvPolynomial.eval_map] using hEvalZeroMod i hi
  have h2 : IsRegularSystemAt T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v hWitness hVanish => hRegularSystem2.2 v hWitness fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact hRegularSystem2.1 i hi
    · have := hVanish i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, Construction6.wittEval] using hAux i hi k
  obtain ⟨x', hXPrime, hXPrimeSpec⟩ := hG p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', hXPrime, fun f hf => ?_⟩
  obtain ⟨s, hs, hSSpec⟩ := exists_nonvanishing_mul_mem_ideal hWittEstimate hRegularityEstimate T ρ x hEvalZeroMod
      hRegularSystem2 hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (Construction6.wittEval p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (weightAtLeastIdeal (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change RationalPairAbove p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [ev_coeff_witt_variables_eq_coeff_eval x' (ρ i) hj]
    have := hXPrimeSpec i hi j (by omega)
    convert this using 2
    simp only [ρ', Construction6.wittEval, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : RationalPairAbove p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle hSSpec
  rw [map_mul] at hmem
  refine RationalPairAbove.of_const_mul_error ?_ hmem
  rw [constant_coeff_ev_base_supplement hXPrime]
  exact hs

end ArithBounds.ProjectiveEstimates.OrderedLevels
