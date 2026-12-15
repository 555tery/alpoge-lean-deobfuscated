/- Reading edition
Bounds sizes of integer linear combinations of sized elements, extracts independent
combinations with small coefficients, and produces monic polynomial relations, combining
these to prove the bounded integral relation reduction.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Vojta.I.IntegralityAfterIntegerShifts
public import P.Vojta.N.NonvanishingAtSmallIntegerPoints
public import P.Vojta.I.IteratedNormalizationWithBoundedShifts
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Vojta.R.RationalPolynomialDenominatorBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 SmallUnivariate coeffNatAbsSum5)
open Fintype (card)

namespace IntegralRelationReduction
open RationalPolynomialBounds

variable {K μ : Type} [Field K] [CharZero K]

def tripleForm {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def rowLinearForm {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem aeval_homogeneousChartPolynomial {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (rowLinearForm A i) = tripleForm A y i := by
  simp [rowLinearForm, tripleForm, map_sum]

theorem isIntegral_of_mem_adjoin2 {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem exists_dual_of_linearIndependent [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (tripleForm A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (tripleForm A y j) fun i => tripleForm A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (tripleForm A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (tripleForm A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (tripleForm A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (tripleForm A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (tripleForm A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine ArithmeticCore.V.Vojta.Size2.iteratedNormalizationStatement.is_integral_of_mem_subalgebra (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [tripleForm]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have hPowBound8 : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (tripleForm A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (hPowBound8 _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, hPD, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (hPowBound8 _ hn)) hind
    obtain ⟨c, hDAux3, hc⟩ := ArithmeticCore.V.Vojta.Size2.shift_integrality_holds ArithmeticCore.V.Vojta.Size2.nonvanishing_small_point_holds ℚ K
      {i // i ≠ j} (tripleForm A y j) (fun i => tripleForm A y i) P D hP0 hPD hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have hEvalEq6 : ∀ k, tripleForm A' y k = tripleForm A y (e k) - (c (e k) : K) * tripleForm A y j := by
      intro k
      simp only [tripleForm, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast hDAux3 _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have hLevelSet : Set.range (tripleForm A' y) =
          Set.range fun i : {i // i ≠ j} => tripleForm A y i - (c i : K) * tripleForm A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (hEvalEq6 k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [hEvalEq6]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (tripleForm A' y))) (tripleForm A y j) := by
        rw [hLevelSet]
        exact hc
      have imported_bound_spec : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (tripleForm A' y))) (tripleForm A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : tripleForm A y i = tripleForm A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * tripleForm A y j := by
            rw [hEvalEq6]
            simp
          rw [hi]
          refine (ArithmeticCore.V.Vojta.Size2.iteratedNormalizationStatement.is_integral_of_mem_subalgebra
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact ArithmeticCore.V.Vojta.Size2.iteratedNormalizationStatement.is_integral_of_mem_subalgebra (natCast_mem _ _)
      exact ArithmeticCore.V.Vojta.Size2.iteratedNormalizationStatement.is_integral_trans_of_forall_mem
        (fun x hx => isIntegral_of_mem_adjoin2 imported_bound_spec hx) (hint m)

theorem exists_algebraic_over_independent_subset {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra hStepError
  have hInjOpt := (hS.option_iff_transcendental (w j)).2 hStepError
  have hBounds2 : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((hBounds2 i h).trans (hBounds2 i' h').symm)
  have hInsert : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert hInjOpt.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [hBounds2 i h]
  have := hmax _ hInsert
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem sized_mono_level {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : Sized2 X L y f) : Sized2 X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem total_degree_map_le9 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem small_homogeneousChartPolynomial [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : Small2 X b (rowLinearForm A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_sum_le _ _) (le_trans ?_ hM)
    calc ∑ m, coeffNatAbsSum5 (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_monomial]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem sized_tripleForm (hS : SizedClosureProperties) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (hLe36 : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, Sized2 X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : Sized2 X (L + endpointCutWeight a 1) T (tripleForm A y i) := by
  have hMuUpper : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← aeval_homogeneousChartPolynomial]
  exact (hS a X L s K μ T y hT hs hLe36 hX hMuUpper hy).1 _ (small_homogeneousChartPolynomial A hL hA hM i)

theorem exists_relation_of_dependent_tripleForm (hS : SizedClosureProperties) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (hLe36 : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, Sized2 X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (hCoordinateDependence : ¬ AlgebraicIndependent ℚ (tripleForm A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + endpointCutWeight a 1 + endpointCutWeight a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (tripleForm A y j) fun i => tripleForm A y i) P = 0 := by
  classical
  obtain ⟨j, S, hjS, hind, halg⟩ := exists_algebraic_over_independent_subset (tripleForm A y) hCoordinateDependence
  have hw : ∀ i, Sized2 X (L + endpointCutWeight a 1) T (tripleForm A y i) := sized_tripleForm hS T y A M hT hs hLe36 hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + endpointCutWeight a 1) s K S T (fun i : S => tripleForm A y i) hT hs
    (hLe36.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (tripleForm A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => hjS (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((total_degree_map_le9 _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (tripleForm A y j) fun i => tripleForm A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (tripleForm A y j) fun i => tripleForm A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem eval_option_equiv_left_eq_aeval6 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem optionEquivLeft_map_comm {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem optionElim_degree_sum {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem small_optionEquivLeft_coeffs {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : Small2 X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, Small2 X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have hdeg : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (optionElim_degree_sum d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra hNonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hNonzero
    have := hdeg k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := hdeg k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold coeffNatAbsSum5
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd

theorem exists_monic_divisor_relation {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, hpPow, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) hpPow
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have hRoot5 : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, eval_option_equiv_left_eq_aeval6, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint hRoot5)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← eval_option_equiv_left_eq_aeval6, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end IntegralRelationReduction

open IntegralRelationReduction RationalPolynomialBounds in
theorem integral_relation_reduction : IntegralRelationReduction := by
  intro hFoundation hFH hS a X L s K μ _ _ _ T y b hT hs hLe36 hX hμ hy hb hint
  classical
  set L₀ := L + endpointCutWeight a 2 with hLogEstimate
  set D := size (L₀ + endpointCutWeight a 1 + endpointCutWeight a 1) with hD
  have hALe4 : a ≤ L₀ := le_trans hLe36 (Nat.le_add_right _ _)
  have hy₀ : ∀ m, Sized2 X L₀ T (y m) := fun m => sized_mono_level hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := mul_shifted_size_pow_le_pow_size hX hμ
  obtain ⟨r, A, hr, hA, hind, hyIntegral⟩ := exists_dual_of_linearIndependent y D (fun ι _ A hι hA hCoordinateDependence =>
    exists_relation_of_dependent_tripleForm hS T y ((D + 1) ^ card μ) hT hs hALe4 hX hμ hy₀ hM ι A hι hA hCoordinateDependence)
  set z := tripleForm A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    ArithmeticCore.V.Vojta.Size2.iteratedNormalizationStatement.is_integral_trans_of_forall_mem (fun x hx => isIntegral_of_mem_adjoin2 hyIntegral hx) hint
  have hzs : ∀ i, Sized2 X (L₀ + endpointCutWeight a 1) T (z i) := fun i => sized_tripleForm hS T y A _ hT hs hALe4 hX hμ hy₀ hA hM i
  have hCardRoots : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨isIntPolyFamily, hPz0, hDegBound8, hPz⟩ := (hS a X (L₀ + endpointCutWeight a 1) s K (Fin r) T z hT hs (hALe4.trans (Nat.le_add_right _ _))
    hX hCardRoots hzs).2 b (sized_mono_level hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set polyQbar := MvPolynomial.map (Int.castRingHom ℚ) isIntPolyFamily with hPolyMap2
  have hMapInj2 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have hPolyNe3 : polyQbar ≠ 0 := fun h => hPz0 (hMapInj2 _ (by rw [← hPolyMap2, h, map_zero]))
  have hPrimeBound : aeval (fun o : Option (Fin r) => o.elim b z) polyQbar = 0 := by
    rw [hPolyMap2, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, hWP, hWAux, hW⟩ := exists_monic_divisor_relation z b hind hbz polyQbar hPrimeBound
  have hAux6 : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, hWAux.coeff_natDegree]
    simp
  have hTotalDeg2 : polyQbar.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hDegBound8.1
  have hTotalDegLe : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := hWP
    have hWNeZero : W ≠ 0 := by rintro rfl; exact hPolyNe3 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact hPolyNe3 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain hWNeZero hV0
    rw [← hV] at this
    omega
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hCoeffHt2 : ∀ α, StatementData.ht (polyQbar.coeff α) ≤ D * Real.log X := by
    intro α
    rw [hPolyMap2, MvPolynomial.coeff_map, eq_intCast]
    have hle : (isIntPolyFamily.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ hDegBound8.2
      by_cases hα : α ∈ isIntPolyFamily.support
      · exact Finset.single_le_sum (f := fun β => (isIntPolyFamily.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (ht_int_cast_le_log_of_nat_abs_le _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have hFH2 := hFH a D ℚ (Option (Fin r)) polyQbar W (D * Real.log X) hcard hPolyNe3 hTotalDeg2 hCoeffHt2 hWP hAux6
  generalize hG : (FourPointHypotheses.baseGrowth a)^[81] = G at hFH2
  have hCoeffBound2 : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (hFoundation a).2.1 81 b
  have hHNonneg : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) hLogXNonneg; linarith)
  obtain ⟨N, liftedPartial, hN, hNormLe12, hNLe13, hNSpec9⟩ := exists_clear_denominators_with_norm_bound W (a + 1) D _ hHNonneg
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) hTotalDegLe hFH2
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have hLamBound2 : coeffNatAbsSum5 liftedPartial ≤ X ^ e := by
    have h1 := exp_height_bound_le_pow hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (coeffNatAbsSum5 liftedPartial : ℝ) ≤ (X : ℝ) ^ e := by
      refine hNSpec9.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := bound_of_polynomial_growth G hLe36 hCoeffBound2
  have hSmall11 : Small2 X e liftedPartial := ⟨hNLe13.trans hfin.1, hLamBound2⟩
  set Q := optionEquivLeft ℤ (Fin r) liftedPartial with hQDef
  set ψ := (aeval (rowLinearForm A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [hQDef, optionEquivLeft_map_comm, hNormLe12, map_mul, optionEquivLeft_C]
  have hLeadCoeff3 : Q.leadingCoeff = C (N : ℤ) := by
    apply hMapInj2 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (hMapInj2 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, hWAux.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have hPsiC2 : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have hScaled : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + endpointCutWeight a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨hDegBound2, hDenPos⟩ := small_optionEquivLeft_coeffs liftedPartial hSmall11
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (hDegBound2.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [hLeadCoeff3, hPsiC2]; exact hScaled), hLeadCoeff3, hPsiC2]
  · rw [Polynomial.coeff_map]
    have hsub := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (rowLinearForm A) (hDenPos k)
      (small_homogeneousChartPolynomial A Nat.one_le_two_pow hA hM)
    exact (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, aeval_homogeneousChartPolynomial, hz]
    rw [Polynomial.eval₂_map, hcomp, eval_option_equiv_left_eq_aeval6, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, hNormLe12,
      map_mul, hW, mul_zero]

end ArithmeticCore.V.AtlasAssembly
