/- Reading edition
Relates algebraic independence to linear independence of derivative vectors and uses
iterated partial derivatives to obtain bounded relations with nonvanishing specialized
derivatives.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)

namespace TranscendenceBoundOfLift

variable {K : Type} [Field K]

section Simple

variable {R : Type} [CommRing R] [Algebra R K]

def specializeToUnivariate3 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom

theorem eval_specialize_to_univariate2 {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (specializeToUnivariate3 y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate3]
  | add p q hp hq => simp_all [specializeToUnivariate3]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate3]

theorem specialize_to_univariate_pderiv_none2 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    specializeToUnivariate3 y (pderiv none P) = (specializeToUnivariate3 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate3]
  | add p q hp hq => simp_all [specializeToUnivariate3]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate3, Derivation.leibniz] <;> ring

theorem exists_nonvanishing_pderiv_at_root [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := specializeToUnivariate3 y P with hq
  have hqPos2 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have hRoot5 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, eval_specialize_to_univariate2]; exact hPx
  set m := q.rootMultiplicity x with hmDef
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hqPos2).mpr hRoot5
  have hNonzero : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hmDef, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hqPos2)
  have hProductBound3 : m ≤ P.totalDegree := by
    have hmLeDeg : m ≤ q.natDegree := by
      by_contra h
      exact hNonzero (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hmLeDeg.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have hIterDeriv2 : ∀ k, specializeToUnivariate3 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', specialize_to_univariate_pderiv_none2, ih]
  refine ⟨m, hm, hProductBound3, ?_, ?_⟩
  · rw [← eval_specialize_to_univariate2, hIterDeriv2]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← eval_specialize_to_univariate2, hIterDeriv2]
    exact hNonzero

theorem val_aeval_of_mem2 {F : Type} [Field F] (z : RationalPoint2 K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have hVal2 : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [RationalPoint2.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, hVal2, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (hVal2 (w' i)).symm)

end Simple

variable [CharZero K]

theorem transcendence_basis_over_bot {ι : Type} {v : ι → K} (hWitness : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hWitness

theorem exists_dual_derivations (derivExists : DualDerivationsExist) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, hDenom2, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, hDT⟩ := derivExists K ⊥ s _ (transcendence_basis_over_bot (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, hDenom2 ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := hDT (e ⟨y b, hDenom2 ⟨b, rfl⟩⟩) (e ⟨y c, hDenom2 ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, hDenom2 ⟨b, rfl⟩⟩ ≠ e ⟨y c, hDenom2 ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]

theorem card_le_of_hypotheses {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h

theorem derivation_aeval_eq_sum_pderiv13 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]


theorem exists_indep_subset_and_algebraic {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra hStepError
  have hInsert : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, hStepError⟩
  have := hmax _ hInsert
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem size_mono10 {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_add_two_eq_fourth_pow (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num

theorem small_mono13 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : Small2 X b P) :
    Small2 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem small_iterated_pderiv3 {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : Small2 X (size n) P) (hk : k ≤ size n) : Small2 X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [size_add_two_eq_fourth_pow]
  set b := size n
  have hIterDeriv2 : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ coeffNatAbsSum5 ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.total_degree_pderiv_le _ i).trans ih.1,
        (ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_pderiv_le4 _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have hBLePow : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have hbSq : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have hProductEstimate : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have hPowTwentyTwo : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(hIterDeriv2 k).1.trans (by omega), (hIterDeriv2 k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hBLePow k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) hProductEstimate

end TranscendenceBoundOfLift

open TranscendenceBoundOfLift in
theorem transcendence_bound_of_lift : TranscendenceBoundOfLift := by
  intro derivExists hSized2 hWeight3 F _ _ 𝒢 β _ y
  classical
  have hrep := (hWeight3 F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun hLin2 => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := exists_dual_derivations derivExists 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra hCoordinateDependence
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := exists_indep_subset_and_algebraic y hCoordinateDependence
    set cutAtSix : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) cutAtSix
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) cutAtSix)
      rw [AlgebraicIndependent.option_iff_transcendental (x := cutAtSix) hS (y i₀), Transcendental, not_not]
      have hr : Set.range cutAtSix = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := exists_nonvanishing_pderiv_at_root cutAtSix (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have hQMap4 : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (hLin2.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := derivation_aeval_eq_sum_pderiv13 (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact hQMap4 hcomp
  · intro a X L f hRInput hy hyR hfR hVanish2
    obtain ⟨hsa, hLimitEq, hX, hH⟩ := hRInput
    have hcard : Fintype.card β ≤ 𝒢.s := card_le_of_hypotheses 𝒢.basis hy
    have hCardSource : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have hCardOption : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra hStepError
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr hStepError
      obtain ⟨d, hd⟩ := exists_dual_derivations derivExists 𝒢.basis hind none
      have h1 := hd none
      have h0 := hVanish2 d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (hSized2 a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa hLimitEq hX hCardSource
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, hMulLe, hQ, hQ'⟩ := exists_nonvanishing_pderiv_at_root y hinj hP0 hPz
    have hb : m ≤ size (L + endpointCutWeight a 1) := hMulLe.trans hPs.1
    have hLiftSmulL := small_iterated_pderiv3 none hX hPs (k := m - 1) (by omega)
    have hOff2 := small_iterated_pderiv3 none hX hPs hb
    have hc : 2 * endpointCutWeight a 1 + 3 ≤ endpointCutWeight a 2 := by
      have h1 : 1000 ≤ endpointCutWeight a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : endpointCutWeight a 2 = endpointCutWeight a 1 * endpointCutWeight a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * endpointCutWeight a 1 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : endpointCutWeight a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, small_mono13 (by omega) (size_mono10 (by omega)) hLiftSmulL, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + endpointCutWeight a 1 + 2
    have hw : ∀ o, 𝒢.weightedSimplex X L₂ (w o) := by
      rintro (_ | b)
      · exact (hWeight3 F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (hWeight3 F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have hAct : 𝒢.weightedSimplex X (L₂ + endpointCutWeight a 1) (aeval w ((pderiv none)^[m] P)) :=
      (hWeight3 F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX hCardOption hw hOff2
    have hRAux : 𝒢.Admissible4 a X (L₂ + endpointCutWeight a 1) 0 :=
      ⟨hsa, by omega, hX, fun H hHNonneg hHs => hH H hHNonneg (small_mono13 (by omega) (size_mono10 (by omega)) hHs)⟩
    have hWitness := ((hWeight3 F 𝒢 a X (L₂ + endpointCutWeight a 1)).2.2.2.2.1 _ hRAux hAct).1 hQ'
    rw [val_aeval_of_mem2 𝒢.z w fun o => (hw o).1] at hWitness
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact hWitness

end ArithmeticCore.V.AtlasAssembly
