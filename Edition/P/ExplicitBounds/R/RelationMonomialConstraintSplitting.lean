/- Reading edition
Splits evaluated relations into auxiliary Witt variables and their differences, then
combines upper and lower weight estimates to establish the relation monomial constraint.
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.ExplicitBounds.S.StageScaleGrowthAndMarginBounds

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

private theorem weight_neg {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem weight_mul_natCast {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem mem_neg_weight_filtration_zero {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittAuxiliary.weightFiltration2 K fun v => -(w v : ℤ)).F 0 :=
  WittAuxiliary.mem_weightFiltration_iff.2 fun a _ => by rw [weight_neg]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem indexWeight_add2 (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
  | single v c => simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem eval_monomial_mem_filtration {S : Type} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : CoordIndex dep → ℤ) (z : CoordinateFamily p ι S)
    (hz : ∀ v : CoordIndex dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : WittMultiIndex dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittAuxiliary.Filtration2.aeval_mem_of_homogeneous Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem indexWeight_indicator_single (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    indexWeight p (indicatorWeight2 T) a = Finsupp.weight (scaledCoordWeight p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', scaled_weight_eq_index_weight_mul hn T a, mul_div_cancel_right₀ _ hp]

private theorem weight_ge_of_neg_filtration (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : CoordPolynomial K dep}
    (h : P ∈ (WittAuxiliary.weightFiltration2 K fun v => -(scaledCoordWeight p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ weightAtLeast p dep K (indicatorWeight2 T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  mem_weightedDegGeOne.2 fun b hb => by
    have hb' := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
    rw [weight_neg, neg_le_neg_iff] at hb'
    rw [indexWeight_indicator_single hn]
    gcongr
    exact_mod_cast hb'

end degrees

section Padic2
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem wittVariables_coeff_of_lt (l : τ) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) := by
  simp [wittVariables, hj]
  rfl

private theorem wittVariables_coeff_of_ge (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = 0 := by
  simp [wittVariables, not_lt.2 hj]

variable [DecidableEq τ]

private theorem monotone_filtration (T : Finset τ) (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p)) :
    Monotone (vanishingFiltration dep (PrimeCoordinates.PrimeFieldClosure p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittAuxiliary.weightFiltration_monotone _ h (AddSubgroup.mem_comap.1 hP))

private theorem mem_translateFiltration_zero (T : Finset τ) (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) : P ∈ (vanishingFiltration dep
        (PrimeCoordinates.PrimeFieldClosure p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_neg_weight_filtration_zero _ _)

variable [Fintype τ]

private theorem wittVariables_degree_bound_one (l : τ) (hl : dep l = n) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p dep (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) 1 m
        (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l) := by
  simpa [hl] using genericWitt_degreeBound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := dep) (n := n) .univ l m

private theorem wittVariables_neg_degree_bound (l : τ) (hl : dep l = n) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v :
        CoordIndex dep => -(scaledCoordWeight p n Finset.univ v : ℤ)) (-1) m
      (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [wittVariables_coeff_of_lt p l hj, show -1 * (p : ℤ) ^ j = -(scaledCoordWeight p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [scaledCoordWeight, hl]]
    exact WittAuxiliary.X_mem_weightFiltration _ _
  · rw [wittVariables_coeff_of_ge p l (not_lt.1 hj)]; exact zero_mem _

end Padic2

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def pairedDepth : Bool × κ → ℕ := fun _ => n

variable (κ) in
def variableSlots : Finset (Bool × κ) := Finset.univ.filter fun quarterMin => quarterMin.1 = false

variable (κ) in
def differenceSlots : Finset (Bool × κ) := Finset.univ.filter fun quarterMin => quarterMin.1 = true

variable (φ n s) in
def splitRelationFamily (ρ : κ → MvPolynomial ι ℤ) :
    CoordinateFamily p (Bool × κ) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s)) := fun quarterMin =>
  if quarterMin.1 then aeval (fun m => wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
      (.inl m)) (ρ quarterMin.2) -
      wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl quarterMin.2))
  else wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl quarterMin.2))

private theorem split_coeff_mem_neg_filtration (ρ : κ → MvPolynomial ι ℤ)
    (v : CoordIndex (pairedDepth κ n)) :
    (splitRelationFamily φ n s p ρ v.1.1).coeff v.1.2 ∈
      (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun w : CoordIndex (defectDepth ι κ φ n s) =>
        -(scaledCoordWeight p n (relationSlots (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(scaledCoordWeight p n (variableSlots κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < defectDepth ι κ φ n s (.inr (.inl c)) := hj
    have hw : (scaledCoordWeight p n (variableSlots κ) ⟨((false, c), j), hj⟩ : ℤ) =
        scaledCoordWeight p n (relationSlots (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ variableSlots κ := by simp [variableSlots]
      have h2 : (.inr (.inl c) : PrimeDefects ι κ φ s) ∈ relationSlots κ := by simp [relationSlots]
      simp only [scaledCoordWeight, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (splitRelationFamily φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      wittVariables_coeff_of_lt p _ hj']
    exact WittAuxiliary.X_mem_weightFiltration _ _
  · rw [show (scaledCoordWeight p n (variableSlots κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [scaledCoordWeight, variableSlots]]
    exact mem_neg_weight_filtration_zero _ _

private theorem split_coeff_mem_translateFiltration (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (tupleGridBound ι n s k + 1)) (v : CoordIndex (pairedDepth κ n)) :
    (splitRelationFamily φ n s p ρ v.1.1).coeff v.1.2 ∈
      (vanishingFiltration (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots κ i)
        (integerWittPoint p _ (evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(scaledCoordWeight p n (differenceSlots κ) v : ℤ)) := by
  let y := integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (scaledCoordWeight p n (differenceSlots κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [scaledCoordWeight, differenceSlots]]
    exact mem_translateFiltration_zero p _ _ _
  let constantFamily := CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s)) y
  have hU : ∀ l ∈ stageSlots κ i, defectDepth ι κ φ n s l = n →
      WittAuxiliary.HasWittDegreeBound (vanishingFiltration (defectDepth ι κ φ n s)
          (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots κ i) y) (-1) (n - 1)
        (wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) l - constantFamily l) := fun l hl hd => by
    exact (sub_const_vanishing_degree_bound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := defectDepth ι κ φ n s) (n := n)
      (stageSlots κ i) y l (m := n - 1) (by rw [hd]; omega)).of_eq2 (by simp [hl, hd])
  have hLiftCast : ∀ l, constantFamily l = ((evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have hAevalRho : aeval (fun m => constantFamily (.inl m)) (ρ c) = constantFamily (.inr (.inl c)) := by
    rw [show (fun m => constantFamily (.inl m)) = integerWittPoint p _ fun m =>
      evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => hLiftCast (.inl m), FiltrationTransfer.aeval_integerWittPoint, hLiftCast]
    rfl
  have hsub := FiltrationTransfer.degreeBound_aeval_sub (monotone_filtration p (stageSlots κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => constantFamily (.inl m))
    (u := fun m => wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m))
    (fun m => by rw [hLiftCast]; exact FiltrationTransfer.degreeBound_intCast _)
    (fun m => hU (.inl m) (by simp [stageSlots]) rfl) (ρ c)
  have he : splitRelationFamily φ n s p ρ (true, c) = (aeval (fun m => wittVariables p (defectDepth ι κ φ n s)
      (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) - aeval (fun m => constantFamily (.inl m)) (ρ c)) +
      -(wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) -
          constantFamily (.inr (.inl c))) := by
    rw [hAevalRho]; simp only [splitRelationFamily, ↓reduceIte]; ring
  rw [show -(scaledCoordWeight p n (differenceSlots κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [scaledCoordWeight, differenceSlots, pairedDepth], he]
  exact (hsub.add (hU _ (by simp [stageSlots]) rfl).neg2) j (by have : j < n := hj; omega)

variable (κ n) in
def pairedSum : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n)) := fun c =>
  wittVariables p (pairedDepth κ n) (PrimeCoordinates.PrimeFieldClosure p) (false, c) +
    wittVariables p (pairedDepth κ n) (PrimeCoordinates.PrimeFieldClosure p) (true, c)

theorem pairedSum_support_weight (B : WittMultiIndex (fun _ : κ => n)) (a : WittMultiIndex (pairedDepth κ n))
    (ha : a ∈ (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (pairedSum κ n p) (monomial B 1)).support) :
    Finsupp.weight (scaledCoordWeight p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (scaledCoordWeight p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := eval_monomial_mem_filtration (weightFiltration p (pairedDepth κ n) (PrimeCoordinates.PrimeFieldClosure p) n .univ)
      (WittAuxiliary.C_mem_weightFiltration _) (fun v => (scaledCoordWeight p n .univ v : ℤ)) (pairedSum κ n p) (fun v => by
        rw [show (scaledCoordWeight p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [scaledCoordWeight]]
        exact ((wittVariables_degree_bound_one p (dep := pairedDepth κ n) (false, v.1.1) rfl v.1.2).add
          (wittVariables_degree_bound_one p (dep := pairedDepth κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast] at h2
    exact_mod_cast h2
  · have h := eval_monomial_mem_filtration
      (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex (pairedDepth κ n) =>
          -(scaledCoordWeight p n .univ v : ℤ))
      (WittAuxiliary.C_mem_weightFiltration _) (fun v => -(scaledCoordWeight p n .univ v : ℤ)) (pairedSum κ n p) (fun v => by
        rw [show -(scaledCoordWeight p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [scaledCoordWeight]]
        exact ((wittVariables_neg_degree_bound p (dep := pairedDepth κ n) (false, v.1.1) rfl v.1.2).add
          (wittVariables_neg_degree_bound p (dep := pairedDepth κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [weight_neg, weight_neg, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem eval_splitRelation_pairedSum (ρ : κ → MvPolynomial ι ℤ) (B : WittMultiIndex (fun _ : κ => n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) (splitRelationFamily φ n s p ρ)
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (pairedSum κ n p) (monomial B 1)) =
      embedBase (κ := κ) (φ := φ) (s := s) p n (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s) :=
    (ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) (splitRelationFamily φ n s p ρ)).toRingHom
  let ε : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
      n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s) :=
    (embedBase (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) m) =
      wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, wittVariables_coeff_of_lt p (dep := fun _ : ι => n) m hjm,
        wittVariables_coeff_of_lt p (dep := defectDepth ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [wittVariables, hjm, ε, embedBase, defectDepth]
  have hTruncateMap : WittVector.truncate n (WittVector.map σ (pairedSum κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (wittVariables p (pairedDepth κ n) (PrimeCoordinates.PrimeFieldClosure p) (b, c))) =
        WittVector.truncate n (splitRelationFamily φ n s p ρ (b, c)) := fun b =>
      truncate_map_ev_genericWitt (dep := pairedDepth κ n) (splitRelationFamily φ n s p ρ) (b, c)
    rw [FiltrationTransfer.map_aeval_int, funext hε, pairedSum, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [splitRelationFamily]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) hTruncateMap
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem split_monomial_weight_le (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : WittMultiIndex (pairedDepth κ n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) (splitRelationFamily φ n s p ρ) (monomial a 1) ∈
      weightAtMost p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 .univ)
          (k * indexWeight p (indicatorWeight2 .univ) a) := by
  have hm : Monotone (weightFiltration p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n .univ).F :=
    WittAuxiliary.weightFiltration_monotone _
  have hw : ∀ l : PrimeDefects ι κ φ s, defectDepth ι κ φ n s l = n → ∀ m, WittAuxiliary.HasWittDegreeBound
      (weightFiltration p _ (PrimeCoordinates.PrimeFieldClosure p) n .univ) 1 m (wittVariables p _
          (PrimeCoordinates.PrimeFieldClosure p) l) :=
    fun l hl m => wittVariables_degree_bound_one p l hl m
  have hsplit : ∀ quarterMin m, WittAuxiliary.HasWittDegreeBound (weightFiltration p _ (PrimeCoordinates.PrimeFieldClosure p) n .univ) k m
      (splitRelationFamily φ n s p ρ quarterMin) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := FiltrationTransfer.hasWittDegreeBound_aeval hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change WittAuxiliary.HasWittDegreeBound _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.of_eq2 (by ring)).add hy.neg2
  have h := eval_monomial_mem_filtration (weightFiltration p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n .univ)
    (WittAuxiliary.C_mem_weightFiltration _)
    (fun v => (k : ℤ) * (scaledCoordWeight p n .univ v : ℤ)) (splitRelationFamily φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (scaledCoordWeight p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [scaledCoordWeight, pairedDepth]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [weight_mul_natCast] at h
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
  rw [WittAuxiliary.weight_nat_cast] at h2
  rw [indexWeight_indicator_single (defectDepth_le hn), indexWeight_indicator_single (dep := pairedDepth κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem split_monomial_relation_weight_ge (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : WittMultiIndex (pairedDepth κ n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) (splitRelationFamily φ n s p ρ) (monomial a 1) ∈
      weightAtLeast p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 (relationSlots κ))
        (indexWeight p (indicatorWeight2 (variableSlots κ)) a) := by
  have h := eval_monomial_mem_filtration (K := PrimeCoordinates.PrimeFieldClosure p) _
    (WittAuxiliary.C_mem_weightFiltration _)
    _ (splitRelationFamily φ n s p ρ) (split_coeff_mem_neg_filtration p ρ) a
  rw [weight_neg] at h
  rw [indexWeight_indicator_single (dep := pairedDepth κ n) (fun _ => le_rfl)]
  exact weight_ge_of_neg_filtration (defectDepth_le hn) _ h

theorem translated_split_monomial_weight_ge (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (tupleGridBound ι n s k + 1)) (a : WittMultiIndex (pairedDepth κ n)) :
    translateWitt (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
             (integerWittPoint p _ (evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) (splitRelationFamily φ n s p ρ) (monomial a 1)) ∈
      weightAtLeast p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 (stageSlots κ i))
        (indexWeight p (indicatorWeight2 (differenceSlots κ)) a) := by
  have h := eval_monomial_mem_filtration (K := PrimeCoordinates.PrimeFieldClosure p) _ (fun _ => mem_translateFiltration_zero p _ _ _) _
    (splitRelationFamily φ n s p ρ)
    (split_coeff_mem_translateFiltration p hn z ρ u i g) a
  rw [weight_neg] at h
  rw [indexWeight_indicator_single (dep := pairedDepth κ n) (fun _ => le_rfl)]
  exact weight_ge_of_neg_filtration (defectDepth_le hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem mem_satisfying_joinExpressions (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : LatticeExpression (ArithmeticCore.Constraint τ V)) (l :
        List (LatticeExpression (ArithmeticCore.Constraint τ
        V)))
    {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (h₀ :
        q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y x) :
    q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y x ⊓
        ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem map_mul_eq_sum_filter_add_sum_filter {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem relation_monomial_constraint : RelationMonomialConstraint := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A hIndex hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (PrimeDefects ι κ φ s)) l, 0 ≤ indicatorWeight2 T l := fun T l => by
    unfold indicatorWeight2; split_ifs <;> norm_num
  have hLiftCongr : ∀ v l, evaluationTuple (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ defectDepth ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (defectDepth_le hn l))
  rw [← eval_splitRelation_pairedSum p ρ B,
    map_mul_eq_sum_filter_add_sum_filter _ _ A (fun a => baseMargin k s * N < indexWeight p (indicatorWeight2 (variableSlots κ)) a)]
  set G := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (pairedSum κ n p) (monomial B 1)
  set σ := ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth κ n) (splitRelationFamily φ n s p ρ)
  have hSupportWeightEq : ∀ a ∈ G.support, indexWeight p (indicatorWeight2 .univ) a = indexWeight p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = indicatorWeight2 .univ from funext fun l => by simp [indicatorWeight2],
      indexWeight_indicator_single (dep := pairedDepth κ n) (fun _ => le_rfl),
      indexWeight_indicator_single (dep := fun _ : κ => n) (fun _ => le_rfl),
      pairedSum_support_weight p B a ha]
  have hPartialSumMem : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      truncatedSpace p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := split_monomial_weight_le (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hSupportWeightEq a (hS ha), show (indicatorWeight2 .univ : PrimeDefects ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [indicatorWeight2]] at h1
      have h2 := mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => baseMargin k s * N < indexWeight p (indicatorWeight2 (variableSlots κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p _ (y' (.inl ())))
          (indicatorWeight2 (relationSlots κ)) (baseMargin k s * N) := by
    refine hmono p _ (evaluationTuple (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => hLiftCongr _ l) subset_rfl ?_
    rw [show integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (evaluationTuple (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [integerWittPoint, evaluationTuple], vanishing_space_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ weightAbove p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (indicatorWeight2 (relationSlots κ)) (baseMargin k s * N) :=
      mem_weight_gt_iff.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (mem_weightedDegGeOne.1 (split_monomial_relation_weight_ge (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mul_mem_weight_gt_of_gt_ge h1 (mem_weightedDegGeOne.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have hFilteredSum : ∀ g : ι → Fin (tupleGridBound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ baseMargin k s * N < indexWeight p (indicatorWeight2 (variableSlots κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
            (integerWittPoint p _ (y' (.inr (.inr (i, g)))))
          (indicatorWeight2 (stageSlots κ i)) (2 * baseMargin k s * N) := fun g => by
    refine hmono p _ (evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => hLiftCongr _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨hMemSupport, hWeightNotGt⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight2 .univ) a =
        indexWeight p (indicatorWeight2 (variableSlots κ)) a + indexWeight p (indicatorWeight2 (differenceSlots κ)) a := by
      rw [← indexWeight_add2]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [indicatorWeight2, variableSlots, differenceSlots]
    have hE : 2 * baseMargin k s * N < indexWeight p (indicatorWeight2 (differenceSlots κ)) a := by
      have := hSupportWeightEq a hMemSupport; have := not_lt.1 hWeightNotGt; linarith
    have h1 : σ (monomial a 1) ∈ translatedWeightAbove (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (integerWittPoint p _ (evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicatorWeight2 (stageSlots κ i)) (2 * baseMargin k s * N) :=
      Submodule.mem_comap.2 (mem_weight_gt_iff.2 fun b hb =>
        hE.trans_le (mem_weightedDegGeOne.1 (translated_split_monomial_weight_ge p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (mul_mem_vanishing_space (hω _) h1 A)
  refine ⟨add_mem (hPartialSumMem _ (Finset.filter_subset _ _)) (hPartialSumMem _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p (defectDepth ι κ φ n s) N y' (gridConstraint κ n i) ⊔
    ArithmeticCore.ConstantTuple2.expressionSubmodule p (defectDepth ι κ φ n s) N y' (relationConstraint κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, hPartialSumMem _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hPartialSumMem _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine mem_satisfying_joinExpressions p _ N y' _ _ (hFilteredSum _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hFilteredSum g

end ArithBounds.PrimeDefectBounds
