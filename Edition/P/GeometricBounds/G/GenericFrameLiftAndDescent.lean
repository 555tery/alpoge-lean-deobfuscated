/- Reading edition
Constructs a generic transcendence frame specializing to a point from a bounded regular
polynomial system and proves an elimination step that either certifies non-exceptionality
or drops a coordinate from the basis.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.H.HeightInequalityForms

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel
open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel

namespace tower_height_bound5
open MvPolynomial

section
variable {σ : Type}

theorem bounded_mono214 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename52 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem total_degree_pderiv_le_of_le_succ3 (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem pderiv_ne_zero_of_mem_vars4 {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem aeval_ne_zero_of_totalDegree_zero {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem exists_bounded_relation_pderiv_ne_zero {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → Bounded2 c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, Bounded2 (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP hdeg _ hz
    exact absurd hz (aeval_ne_zero_of_totalDegree_zero z hP (Nat.le_zero.mp hdeg))
  | succ k ih =>
    intro c P hP hdeg hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, bounded_mono214 (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (aeval_ne_zero_of_totalDegree_zero z hP h0)
      · have hAtZero := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at hAtZero
        obtain ⟨m, hm, i, hmi⟩ := hAtZero
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, hjAux3⟩ := ih (2 * c) (pderiv i P) (pderiv_ne_zero_of_mem_vars4 hi)
          (total_degree_pderiv_le_of_le_succ3 i P k hdeg) (bounded_pderiv hb i) (h i)
        refine ⟨Q, ?_, hQz, hjAux3⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem eq_zero_of_aeval_algebraicIndependent {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem alg_of_size_comp_equiv {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : AlgOfSize2 g y x) : AlgOfSize2 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    bounded_rename52 hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem generic_frame_of_regular_system (lift : charZeroPolynomialStatement) (hTriangular2 : JacobianStatement)
    (dual : LogJacobianBounds.DualDerivationsExist2)
    (ext : LogJacobianBounds.DerivationBasisExtensionality) {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff :
        Size2.BoxEstimates G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (hRhoPos : ρ 0 = X 0) (hRhoIneq : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded2 b (ρ i)) (het : IsRegularSystemAt T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : DifferentialFieldPresentation d, X.StructuralData (G b) X.y ∧ Specialises2 X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, hZeroTerm, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have hRegular27 := hTriangular2 (Fin (d + 2)) K F T ρ w y hspec hZeroTerm het
  have hAtomCount2 := additionLawsExistIff.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb hRegular27
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let AuxIndex2 : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have hAuxEstimate5 : Function.Injective AuxIndex2 := fun a b h => e.injective (Subtype.ext h)
  have hIndepAux8 : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have hIndep2 : AlgebraicIndependent ℚ (w ∘ AuxIndex2) := hIndepAux8
  have hBudgetNonneg4 : ∀ l, AlgOfSize2 (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => alg_of_size_comp_equiv (y := fun t : T => w t) e (hAtomCount2 l)
  have hsz' : ∀ l, AlgOfSize2 (G b) (w ∘ AuxIndex2) (w l) := hBudgetNonneg4
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [hRhoPos] using hZeroTerm 0 h0
  have hw1 : w 1 = 1 := by
    have := hZeroTerm 1 h1
    rw [hRhoIneq] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ AuxIndex2))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ AuxIndex2)) :=
      AlgebraicIndependent.option_iff.mpr ⟨hIndep2, hna⟩
    exact hH (eq_zero_of_aeval_algebraicIndependent hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ AuxIndex2) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hIndep2, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ AuxIndex2))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ AuxIndex2) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, hDualSpec2⟩ := dual K ⊥ (Fin T.card) (w ∘ AuxIndex2) hbot
  have hDualEval2 : ∀ i j, D i (w (AuxIndex2 j)) = if i = j then 1 else 0 := hDualSpec2
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ AuxIndex2) j)) hc
    simpa [hDualEval2] using this
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ AuxIndex2) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ AuxIndex2) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [hDualEval2]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hBasisDual : IsDualToCoordinates (Module.Basis.mk hli homogeneous_eq_span_variable_pow) (w ∘ AuxIndex2) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact hDualSpec2 i j
  let X : DifferentialFieldPresentation d := DifferentialFieldPresentation.mk K T.card w AuxIndex2
      (Module.Basis.mk hli homogeneous_eq_span_variable_pow) hinj hw0 hw1 htop hbasis hBasisDual
  refine ⟨X, ?_, hspec, fun j => (e j).2, hAuxEstimate5⟩
  show d + 2 ≤ G b ∧ ∀ i, AlgOfSize2 (G b) (w ∘ AuxIndex2) (w i)
  exact ⟨hdb.trans (hG.lowerTail b).le, hsz'⟩


theorem regular_system_drop_or_nonexceptional (lift : charZeroPolynomialStatement) (hTriangular2 :
    JacobianStatement) (dual : LogJacobianBounds.DualDerivationsExist2)
    (ext : LogJacobianBounds.DerivationBasisExtensionality) {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff :
        Size2.BoxEstimates G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (third_joint_of_generation_and_bounds : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (hRhoPos : ρ 0 = X 0) (hRhoIneq : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded2 b (ρ i)) (het : IsRegularSystemAt T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : DifferentialFieldPresentation d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.StructuralData s X.y ∧ Specialises2 X.y y ∧
      ¬ Exceptional2 (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, Bounded2 (G^[12] b) (ρ' i)) ∧
        IsRegularSystemAt (T.erase t) ρ' y := by
  obtain ⟨X, hFrameCond, hspec, hT, hTi⟩ :=
    generic_frame_of_regular_system lift hTriangular2 dual ext hG additionLawsExistIff hy hRhoPos hRhoIneq h0 h1 hb het
        (third_joint_of_generation_and_bounds.trans hgb)
  have hGrowth : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : Exceptional2 (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, hErrorBound, hEstimate11⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      exists_bounded_relation_pderiv_ne_zero (y ∘ X.T) (G^[10] b) (G^[10] b) H hH hErrorBound.1 hErrorBound hEstimate11
    have hPowLe : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.val_prod_le_add (hG.two_pow_le_growth le_rfl) (hG.up le_rfl (by norm_num))
    have hNeZero : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hNeZero, hRhoPos]
    · rw [Function.update_of_ne hne1, hRhoIneq]
    · intro i hi
      by_cases CanMatch : i = X.T j
      · subst CanMatch
        rw [Function.update_self]
        exact bounded_mono214 hPowLe (bounded_rename52 hQb _)
      · rw [Function.update_of_ne CanMatch]
        exact bounded_mono214 (hG.le_growth_iterate 12 b)
          (hb i fun hiAux2 => hi (Finset.mem_erase.mpr ⟨CanMatch, hiAux2⟩))
    · constructor
      · intro i hi
        by_cases CanMatch : i = X.T j
        · subst CanMatch
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne CanMatch]
          exact het.1 i fun hiAux2 => hi (Finset.mem_erase.mpr ⟨CanMatch, hiAux2⟩)
      · intro v hWitness hsum
        have hSumZero6 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at hSumZero6
        have hPointwise : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases hLogT : l ∈ T
          · rw [hWitness l (Finset.mem_erase.mpr ⟨hl, hLogT⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact hLogT (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => hPointwise l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at hSumZero6
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp hSumZero6 with h | h
          · exact h
          · exact absurd h hj
        have hVZero : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact hWitness l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v hVZero fun i hi => ?_
        have CanMatch : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne CanMatch] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.lowerTail b).le, hGrowth.le, hFrameCond, hspec, ?_⟩
    rwa [hGrowth]

theorem exists_bounded_nonexceptional_lift (lift : charZeroPolynomialStatement) (hTriangular2 : JacobianStatement)
    (dual : LogJacobianBounds.DualDerivationsExist2)
    (ext : LogJacobianBounds.DerivationBasisExtensionality) {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff :
        Size2.BoxEstimates G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (third_joint_of_generation_and_bounds : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, Bounded2 b (ρ i)) → IsRegularSystemAt T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : DifferentialFieldPresentation d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.StructuralData s X.y ∧
        Specialises2 X.y y ∧ ¬ Exceptional2 (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm hRhoPos hRhoIneq h0 h1 hb het hgb
    rcases regular_system_drop_or_nonexceptional lift hTriangular2 dual ext hG additionLawsExistIff hy
        third_joint_of_generation_and_bounds hRhoPos hRhoIneq h0 h1 hb het hgb with
      ⟨s, X, hFirst, h2', hTLe, hFour2, hFiveBound⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, hFirst, h2', hTLe, hFour2, hFiveBound⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm hRhoPos hRhoIneq h0 h1 hb het hgb
    rcases regular_system_drop_or_nonexceptional lift hTriangular2 dual ext hG additionLawsExistIff hy
        third_joint_of_generation_and_bounds hRhoPos hRhoIneq h0 h1 hb het hgb with
      ⟨s, X, hFirst, h2', hTLe, hFour2, hFiveBound⟩ | ⟨t, ρ', ht, hRhoNe2, hOneLeRho, hb', hRegular6⟩
    · exact ⟨s, X, hFirst, h2'.trans (hG.iterate_growth_le_tower (by omega) le_rfl), hTLe, hFour2, hFiveBound⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, hFirst, h2', hTLe, hFour2, hFiveBound⟩ := ih (G^[12] b) (T.erase t) ρ' hcard hRhoNe2 hOneLeRho
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        hRegular6 (hgb.trans (hG.le_growth_iterate 12 b))
      refine ⟨s, X, hFirst, h2'.trans ?_, hTLe, hFour2, hFiveBound⟩
      rw [← Function.iterate_add_apply]
      exact hG.iterate_growth_le_tower (by omega) le_rfl

end tower_height_bound5

theorem tower_height_bound5 : TowerHeightBound := by
  intro lift hTriangular2 dual ext G hG additionLawsExistIff g d F _ _ y third_joint_of_generation_and_bounds hy hy0 hy1
  have hPair2 : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let ten_pow_eight_le_T : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let hRhoPositive : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have hT0 : ∀ i, i ∉ ten_pow_eight_le_T ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [ten_pow_eight_le_T, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hVar2 : hRhoPositive 0 = MvPolynomial.X 0 := by simp [hRhoPositive]
  have hRhoOne2 : hRhoPositive 1 = MvPolynomial.X 1 - 1 := by simp [hRhoPositive, hPair2.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have hNonneg6 : ∀ i ∉ ten_pow_eight_le_T, Bounded2 g (hRhoPositive i) := by
    intro i hi
    have L := polynomial_bound_properties2 (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (hT0 i).mp hi with rfl | rfl
    · rw [hVar2]
      exact tower_height_bound5.bounded_mono214 (by omega) (L.2.2.1 0)
    · rw [hRhoOne2, hX1]
      have L2 := polynomial_bound_properties2 (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact tower_height_bound5.bounded_mono214 (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have hRegularSystem3 : IsRegularSystemAt ten_pow_eight_le_T hRhoPositive y := by
    constructor
    · intro i hi
      rcases (hT0 i).mp hi with rfl | rfl
      · rw [hVar2, MvPolynomial.aeval_X]
        exact hy0
      · rw [hRhoOne2]
        simp [hy1]
    · intro v hWitness hsum
      have e0 := hsum 0 ((hT0 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((hT0 1).mpr (Or.inr rfl))
      rw [hVar2] at e0
      rw [hRhoOne2] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases hLowerBound : l = 0
      · rw [hLowerBound]
        exact e0
      · by_cases hLamBound2 : l = 1
        · rw [hLamBound2]
          exact e1
        · exact hWitness l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLowerBound, hLamBound2⟩))
  have hcard : ten_pow_eight_le_T.card ≤ d + 2 := by
    simpa using Finset.card_le_univ ten_pow_eight_le_T
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := tower_height_bound5.exists_bounded_nonexceptional_lift lift hTriangular2
      dual ext hG additionLawsExistIff hy third_joint_of_generation_and_bounds
    (d + 2) g ten_pow_eight_le_T hRhoPositive hcard hVar2 hRhoOne2 (fun h => ((hT0 0).mpr (Or.inl rfl)) h)
    (fun h => ((hT0 1).mpr (Or.inr rfl)) h) hNonneg6 hRegularSystem3 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.iterate_le_jump ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := third_joint_of_generation_and_bounds.trans (hG.le_growth_iterate 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.billion_le_growth_iterate_three g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.val_prod_le_add c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.val_add_le p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
