/- Reading edition
Combines bounds on exceptional points with polynomial decomposition over the base field to
select tuples preserving two simultaneous nonvanishing conditions.
-/

module
public import P.Consequences.T.TriangularDerivativesAndPointSelection
import P.Consequences.C.CurveDerivationsAndDegreeCompatibility

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds CurveDegreeCompatibility

private theorem totalDegree_aeval_linear_le {R σ τ S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hf i)

private theorem exists_independent_coeff_decomposition {F K σ : Type} [Field F] [Field K] [Algebra F K]
    (p : MvPolynomial σ K) :
    ∃ (r : ℕ) (e : Fin r → K) (C : Fin r → MvPolynomial σ F), LinearIndependent F e ∧
      p = ∑ k, MvPolynomial.C (e k) * MvPolynomial.map (algebraMap F K) (C k) ∧
      ∀ k, (C k).totalDegree ≤ p.totalDegree := by
  classical
  set V : Submodule F K := Submodule.span F (↑(p.support.image fun m => p.coeff m) : Set K) with hV
  have hmem : ∀ m, p.coeff m ∈ V := by
    intro m
    by_cases hm : m ∈ p.support
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact V.zero_mem
  have : FiniteDimensional F V := FiniteDimensional.span_finset F _
  let b := Module.finBasis F V
  let c : (σ →₀ ℕ) → V := fun m => ⟨p.coeff m, hmem m⟩
  let C : Fin (finrank F V) → MvPolynomial σ F := fun k =>
    ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (c m) k)
  have hC : ∀ k m, (C k).coeff m = if m ∈ p.support then b.repr (c m) k else 0 := by
    intro k m
    simp only [C, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨finrank F V, fun k => (b k : K), C, ?_, ?_, fun k => ?_⟩
  · exact b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  · ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hC]
    by_cases hm : m ∈ p.support
    · simp only [hm, ite_true]
      have h := congrArg Subtype.val (b.sum_repr (c m))
      rw [Submodule.coe_sum] at h
      have h' : ∑ i, ((b.repr (c m) i • b i : V) : K) = p.coeff m := h
      rw [← h']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def, mul_comm]
    · simp [hm, MvPolynomial.notMem_support_iff.mp hm]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)

section Choice
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_aeval_eq_eval_value (hV : PlaceResidueProperties) {ψ : Type} (Ψ : ψ → K) (O : points2 F K)
    (hO : ∀ f, Ψ f ∈ O.1)
    (q : MvPolynomial ψ F) :
    residueValue O (MvPolynomial.aeval Ψ q) = MvPolynomial.eval (fun f => residueValue O (Ψ f)) q := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hmem : ∀ q : MvPolynomial ψ F, MvPolynomial.aeval Ψ q ∈ O.1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simpa [MvPolynomial.aeval_C] using O.2.1 c
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p i hp => simpa using mul_mem hp (hO i)
  have hAdd2 : ∀ a b : K, a ∈ O.1 → b ∈ O.1 → residueValue O (a + b) = residueValue O a + residueValue O b := by
    intro a b ha hb
    have h1 : φ ⟨a + b, add_mem ha hb⟩ = residueValue O (a + b) := hφ _
    have h2 : φ ⟨a, ha⟩ = residueValue O a := hφ _
    have h3 : φ ⟨b, hb⟩ = residueValue O b := hφ _
    rw [← h1, ← h2, ← h3, ← map_add]
    rfl
  have hmul : ∀ a b : K, a ∈ O.1 → b ∈ O.1 → residueValue O (a * b) = residueValue O a * residueValue O b := by
    intro a b ha hb
    have h1 : φ ⟨a * b, mul_mem ha hb⟩ = residueValue O (a * b) := hφ _
    have h2 : φ ⟨a, ha⟩ = residueValue O a := hφ _
    have h3 : φ ⟨b, hb⟩ = residueValue O b := hφ _
    rw [← h1, ← h2, ← h3, ← map_mul]
    rfl
  induction q using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hc c
  | add p q hp hq => rw [map_add, hAdd2 _ _ (hmem p) (hmem q), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, hmul _ _ (hmem p) (hO i), hp]; simp

omit [NumberField F] in
private theorem exists_points_eval_both_ne_zero {D : Derivation F K K} {A M : Type} [DecidableEq A] [DecidableEq M]
    (P : IndependentCurveCopies D (A ⊕ M)) {ψ : Type} (Ψ : ψ → K) (t : K) (T : Set (points2 F K)) (hNonzero : T.Nonempty)
        (LocalChartData N : ℕ)
    (step : ∀ (q : MvPolynomial ψ F) (p : F[X]), q.totalDegree ≤ LocalChartData → MvPolynomial.aeval Ψ q ≠ 0 →
        p ≠ 0 →
      p.natDegree ≤ N → ∃ O ∈ T, MvPolynomial.eval (fun f => residueValue O (Ψ f)) q ≠ 0 ∧ p.eval
          (residueValue O t) ≠ 0) :
    ∀ (n : ℕ) (e : Fin n → M) (Q : MvPolynomial (Fin n × ψ) F) (R : MvPolynomial (Fin n) F),
      Q.totalDegree ≤ LocalChartData → R.totalDegree ≤ N →
      MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2)) Q ≠ 0 → R ≠ 0 →
      ∃ x : Fin n → points2 F K, (∀ i, x i ∈ T) ∧
        MvPolynomial.eval (fun v => residueValue (x v.1) (Ψ v.2)) Q ≠ 0 ∧
        MvPolynomial.eval (fun i => residueValue (x i) t) R ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro e Q R _ _ hQ hR
    obtain ⟨O, hO⟩ := hNonzero
    refine ⟨fun _ => O, fun _ => hO, ?_, ?_⟩
    · rw [MvPolynomial.eq_C_of_isEmpty Q] at hQ ⊢
      rw [MvPolynomial.eval_C]
      intro h0
      exact hQ (by rw [MvPolynomial.aeval_C, h0, map_zero])
    · rw [MvPolynomial.eq_C_of_isEmpty R] at hR ⊢
      rw [MvPolynomial.eval_C]
      intro h0
      exact hR (by rw [h0, map_zero])
  | succ n ih =>
    intro e Q R hQAux hRAux hQ hR
    classical
    let sub : Fin (n + 1) × ψ → MvPolynomial (Fin n × ψ) K := fun v =>
      Fin.cases (MvPolynomial.C (Ψ v.2)) (fun a => MvPolynomial.X (a, v.2)) v.1
    have hsub : ∀ v, (sub v).totalDegree ≤ 1 := by
      rintro ⟨i, f⟩
      cases i using Fin.cases with
      | zero => simp [sub]
      | succ a => simp [sub, MvPolynomial.totalDegree_X]
    obtain ⟨r, hIdentity5, C, heAux2, hsum, hCProp⟩ := exists_independent_coeff_decomposition (F := F) (MvPolynomial.aeval sub Q)
    have hSubstDeg : (MvPolynomial.aeval sub Q).totalDegree ≤ LocalChartData :=
        (totalDegree_aeval_linear_le sub hsub Q).trans hQAux
    let laurentEvalLinear : MvPolynomial (Fin n × ψ) K →+* P.L :=
      MvPolynomial.eval₂Hom (P.x (.inr (e 0))).toRingHom fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)
    have hL : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
        laurentEvalLinear (MvPolynomial.aeval sub Q') = MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2))
                Q' := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C c => simp [laurentEvalLinear]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        congr 1
        obtain ⟨i, f⟩ := v
        cases i using Fin.cases with
        | zero => simp [laurentEvalLinear, sub]
        | succ a => simp [laurentEvalLinear, sub]
    have hL4 : ∀ C' : MvPolynomial (Fin n × ψ) F, laurentEvalLinear (MvPolynomial.map (algebraMap F K) C') =
        MvPolynomial.aeval (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) C' := by
      intro C'
      induction C' using MvPolynomial.induction_on with
      | C c => simp [laurentEvalLinear]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
        congr 1
        simp [laurentEvalLinear]
    have hListSum : MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2)) Q =
        ∑ k, P.x (.inr (e 0)) (hIdentity5 k) * MvPolynomial.aeval
            (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) (C k) := by
      rw [← hL, hsum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hL4]
      simp [laurentEvalLinear]
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hListSum ▸ hQ)
    have hk₀' : MvPolynomial.aeval (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) (C k₀) ≠ 0 :=
      right_ne_zero_of_mul hk₀
    have hR' : MvPolynomial.finSuccEquiv F n R ≠ 0 := by
      rw [Ne, EmbeddingLike.map_eq_zero_iff]
      exact hR
    obtain ⟨j, hj⟩ : ∃ j, (MvPolynomial.finSuccEquiv F n R).coeff j ≠ 0 := by
      by_contra h
      push Not at h
      exact hR' (Polynomial.ext h)
    have hjBound2 : ((MvPolynomial.finSuccEquiv F n R).coeff j).totalDegree ≤ N :=
      le_trans (Nat.le_add_right _ _)
          ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le R j hj).trans hRAux)
    obtain ⟨x', hxMem6, hxQ, hxR⟩ := ih (fun a => e a.succ) (C k₀) _ ((hCProp k₀).trans hSubstDeg) hjBound2 hk₀' hj
    let extensionCandidates : Fin n × ψ → F := fun v => residueValue (x' v.1) (Ψ v.2)
    let linForm : Fin (n + 1) × ψ → MvPolynomial ψ F := fun v =>
      Fin.cases (MvPolynomial.X v.2) (fun a => MvPolynomial.C (residueValue (x' a) (Ψ v.2))) v.1
    have hDegLeOne2 : ∀ v, (linForm v).totalDegree ≤ 1 := by
      rintro ⟨i, f⟩
      cases i using Fin.cases with
      | zero => simp [linForm, MvPolynomial.totalDegree_X]
      | succ a => simp [linForm]
    let evalBivariate6 : MvPolynomial (Fin n × ψ) K →+* K := MvPolynomial.eval fun v => algebraMap F K (extensionCandidates v)
    have hK : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
        MvPolynomial.aeval Ψ (MvPolynomial.aeval linForm Q') = evalBivariate6 (MvPolynomial.aeval sub Q') := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C c => simp [evalBivariate6]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        obtain ⟨i, f⟩ := v
        cases i using Fin.cases with
        | zero => simp [evalBivariate6, sub, linForm]
        | succ a => simp [evalBivariate6, sub, linForm, extensionCandidates]
    have hKC : ∀ C' : MvPolynomial (Fin n × ψ) F, evalBivariate6 (MvPolynomial.map (algebraMap F K) C') =
        algebraMap F K (MvPolynomial.eval extensionCandidates C') := by
      intro C'
      induction C' using MvPolynomial.induction_on with
      | C c => simp [evalBivariate6]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X]
        congr 1
        simp [evalBivariate6]
    set q : MvPolynomial ψ F := MvPolynomial.aeval linForm Q with hq
    have hqNe2 : MvPolynomial.aeval Ψ q ≠ 0 := by
      rw [hq, hK, hsum, map_sum]
      intro h0
      have h1 : ∑ k, MvPolynomial.eval extensionCandidates (C k) • hIdentity5 k = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hKC, Algebra.smul_def, mul_comm]
        simp [evalBivariate6]
      exact hxQ (Fintype.linearIndependent_iff.mp heAux2 _ h1 k₀)
    have hqBound : q.totalDegree ≤ LocalChartData := (totalDegree_aeval_linear_le linForm hDegLeOne2 Q).trans hQAux
    set p : F[X] := Polynomial.map (MvPolynomial.eval fun i => residueValue (x' i) t)
        (MvPolynomial.finSuccEquiv F n R) with hp
    have hpne : p ≠ 0 := by
      intro h0
      apply hxR
      have := congrArg (fun p : F[X] => p.coeff j) h0
      simpa [hp, Polynomial.coeff_map] using this
    have hpd : p.natDegree ≤ N := by
      refine (Polynomial.natDegree_map_le).trans ?_
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree R 0).trans hRAux
    obtain ⟨O, hTerm, hOrdBound, hOrbitImage⟩ := step q p hqBound hqNe2 hpne hpd
    refine ⟨Fin.cons O x', fun i => ?_, ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using hTerm
      | succ a => simpa using hxMem6 a
    · have hRealization : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
          MvPolynomial.eval
              (fun v => residueValue ((Fin.cons O x' : Fin (n + 1) → points2 F K) v.1) (Ψ v.2)) Q' =
          MvPolynomial.eval (fun f => residueValue O (Ψ f)) (MvPolynomial.aeval linForm Q') := by
        intro Q'
        induction Q' using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p₁ v h₁ =>
          rw [map_mul, map_mul, map_mul, h₁]
          congr 1
          obtain ⟨i, f⟩ := v
          cases i using Fin.cases with
          | zero => simp [linForm]
          | succ a => simp [linForm]
      have := hRealization Q
      rw [this]
      exact hOrdBound
    · have : (fun i => residueValue ((Fin.cons O x' : Fin (n + 1) → points2 F K) i) t) =
          (Fin.cons (residueValue O t) (fun i => residueValue (x' i) t) : Fin (n + 1) → F) := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ a => simp
      rw [this, MvPolynomial.eval_eq_eval_mv_eval']
      exact hOrbitImage

end Choice

section Choice
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem encard_bi_union_le_card_mul {α β : Type} (s : Finset β) (S : β → Set α) (m : ℕ∞)
    (h : ∀ c ∈ s, (S c).encard ≤ m) : (⋃ c ∈ s, S c).encard ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    push_cast
    rw [add_mul, one_mul, add_comm]
    exact add_le_add (ih fun c hc => h c (Finset.mem_insert_of_mem hc))
        (h a (Finset.mem_insert_self a s))

open IntermediateField in
private theorem exists_point_eval_both_ne_zero (hV : PlaceResidueProperties) {G : ℕ →
    ℕ} (hR : FunctionArithmeticAndValueBounds G) {P₀ : F[X][X]} {t y : K}
    {g : ℕ}
    (hCongr3 : importedIsModel P₀ t y) (hIndexWeightEq : DegreeLe2 P₀ g) {ψ : Type} [Fintype ψ] (Ψ : ψ → K)
    (hΨ : ∀ f, ∃ H, DegreeCompatible F t y g H (Ψ f)) (T : Set (points2 F K)) (hT : ∀ O ∈ T, ∀ f, Ψ f ∈ O.1)
        (LocalChartData N : ℕ)
    (hCountBound : ((G ((Fintype.card ψ + 1) * (LocalChartData + 1) * (g + 1)) + N * (2 * g) : ℕ) : ℕ∞) < T.encard)
    (q : MvPolynomial ψ F) (p : F[X]) (hq : q.totalDegree ≤ LocalChartData) (ha : MvPolynomial.aeval Ψ q ≠ 0)
    (hp : p ≠ 0) (hNotDvd : p.natDegree ≤ N) :
    ∃ O ∈ T, MvPolynomial.eval (fun f => residueValue O (Ψ f)) q ≠ 0 ∧ p.eval (residueValue O t) ≠ 0 := by
  classical
  set n := (Fintype.card ψ + 1) * (LocalChartData + 1) * (g + 1) with hn
  obtain ⟨D, hD⟩ := exists_derivation_apply_param_eq_one hCongr3
  obtain ⟨H', hHReal, hrep⟩ := exists_degree_compatible_mv_aeval Ψ hΨ q hq (height2 P₀)
  have hgn : g ≤ n := by
    rw [hn]
    calc g ≤ g + 1 := Nat.le_succ g
      _ = 1 * 1 * (g + 1) := by ring
      _ ≤ (Fintype.card ψ + 1) * (LocalChartData + 1) * (g + 1) := by gcongr <;> omega
  have hP0Deg2 : DegreeLe2 P₀ n := ⟨hIndexWeightEq.1.trans hgn, fun i => (hIndexWeightEq.2 i).trans hgn⟩
  have hZeroTerm := ((hR F K P₀ t y D n H' hCongr3 hD hP0Deg2 hHReal).2 _ _ hrep hrep).2.1 ha
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hCongr3.natDegree_eq ▸ hCongr3.natDegree_pos)
  have hrank : finrank F⟮t⟯ K ≤ g := hCongr3.natDegree_eq ▸ hIndexWeightEq.1
  have hRoot5 : {O : points2 F K | p.eval (residueValue O t) = 0}.encard ≤ ((N * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : {O : points2 F K | p.eval (residueValue O t) = 0} ⊆
        ⋃ c ∈ p.roots.toFinset, {O : points2 F K | residueValue O t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Multiset.mem_toFinset, exists_prop]
      exact ⟨_, (Polynomial.mem_roots hp).mpr hO, rfl⟩
    have hPowLe := encard_bi_union_le_card_mul p.roots.toFinset (fun c => {O : points2 F K | residueValue O t = c})
      ((2 * g : ℕ) : ℕ∞) fun c _ =>
        ((hV F K).2 t hCongr3.transcendental hfin c).trans
          (by exact_mod_cast Nat.mul_le_mul_left 2 hrank)
    have hcard : p.roots.toFinset.card ≤ N :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hNotDvd)
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := hPowLe
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (2 * g) hcard
  have key : ∀ S₁ S₂ : Set (points2 F K), S₁.encard ≤ (G n : ℕ∞) → S₂.encard ≤
      ((N * (2 * g) : ℕ) : ℕ∞) →
      (∀ O ∈ T, O ∈ S₁ ∨ O ∈ S₂) → False := by
    intro S₁ S₂ h₁ h₂ hcov
    have hle : T.encard ≤ ((G n + N * (2 * g) : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard fun O hO => hcov O hO).trans ((Set.encard_union_le _ _).trans ?_)
      push_cast
      exact add_le_add h₁ (by exact_mod_cast h₂)
    exact absurd (hCountBound.trans_le hle) (lt_irrefl _)
  by_contra hcon
  push Not at hcon
  refine key _ _ hZeroTerm hRoot5 fun O hO => ?_
  by_cases h0 : MvPolynomial.eval (fun f => residueValue O (Ψ f)) q = 0
  · left
    left
    rw [value_aeval_eq_eval_value hV Ψ O (hT O hO) q]
    exact h0
  · exact Or.inr (hcon O hO h0)

end Choice

theorem simultaneous_nonvanishing_selection : PointTupleAvoidanceReduction := by
  intro hV hB G hG hR F K _ _ _ _ P₀ t y D g N H A M φ _ _ _ _ _ P Φ 𝒲 R T hCongr3 hIndexWeightEq hcard hrep hT
      hGValid hSizePos2
    hDegR hCountBound
  classical
  obtain ⟨hlt, -, -, hmono, hBounded2, -⟩ := hB G hG
  let Ψ : Option φ → K := fun o => o.elim t Φ
  have hΨ : ∀ o, ∃ H, DegreeCompatible F t y (g + 1) H (Ψ o) := by
    rintro (_ | f)
    · obtain ⟨H₁, h₁⟩ := exists_degree_compatible_parameter (F := F) t y
      exact ⟨H₁, degree_compatible_mono h₁ (by omega) le_rfl⟩
    · exact ⟨H, degree_compatible_mono (hrep f) (by omega) le_rfl⟩
  have hPsiMem16 : ∀ O ∈ T, ∀ o, Ψ o ∈ O.1 := by
    rintro O hO (_ | f)
    · exact (hT O hO).1
    · exact (hT O hO).2 f
  have hDegreeOne : DegreeLe2 P₀ (g + 1) :=
      ⟨hIndexWeightEq.1.trans (by omega), fun i => (hIndexWeightEq.2 i).trans (by omega)⟩
  let eqv := Fintype.equivFin M
  let Q : MvPolynomial (Fin (Fintype.card M) × Option φ) F :=
    MvPolynomial.rename (fun v : M × φ => (eqv v.1, some v.2)) (∏ h ∈ 𝒲, h)
  let R' : MvPolynomial (Fin (Fintype.card M)) F := MvPolynomial.rename eqv R
  have hQAux : Q.totalDegree ≤ g * g := by
    refine (MvPolynomial.totalDegree_rename_le _ _).trans
        ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ g fun h hh => (hGValid h hh).1).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hRAux : R'.totalDegree ≤ N := (MvPolynomial.totalDegree_rename_le _ _).trans hDegR
  have hQ : MvPolynomial.aeval (fun v => P.x (.inr (eqv.symm v.1)) (Ψ v.2)) Q ≠ 0 := by
    rw [MvPolynomial.aeval_rename, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun h hh => ?_
    have hf : ((fun v : Fin (Fintype.card M) × Option φ => P.x (.inr (eqv.symm v.1)) (Ψ v.2)) ∘
        fun v : M × φ => (eqv v.1, some v.2)) = fun p : M × φ => P.x (.inr p.1) (Φ p.2) := by
      funext v
      simp [Ψ]
    rw [hf]
    exact (hGValid h hh).2
  have hR' : R' ≠ 0 := fun h0 =>
    hSizePos2 (MvPolynomial.rename_injective _ eqv.injective (by rw [map_zero]; exact h0))
  have hNonzero : T.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hCountBound)
  set b := g + N with hb
  have lift : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ b b hij le_rfl)
  have hg0 : g ≤ G^[1] b := lift (by simp [hb]) (Nat.zero_le 1)
  have hNBound : N ≤ G^[1] b := lift (by simp [hb]) (Nat.zero_le 1)
  have h1 : 1 ≤ G^[1] b := by
    change 1 ≤ G b
    exact Nat.lt_of_le_of_lt (Nat.zero_le b) (hlt b)
  have hg1 : g + 1 ≤ G^[2] b := (hBounded2 1 b g 1 hg0 h1).1
  have h2 : 1 + 1 ≤ G^[2] b := (hBounded2 1 b 1 1 h1 h1).1
  have hφg : Fintype.card φ ≤ g := by omega
  have hgg : g * g + 1 ≤ G^[3] b := (hBounded2 2 b (g * g) 1 (lift (hBounded2 1 b g g hg0 hg0).2.1 le_rfl)
    (lift h1 (by norm_num))).1
  have hg2 : g + 1 + 1 ≤ G^[3] b := (hBounded2 2 b (g + 1) 1 hg1 (lift h1 (by norm_num))).1
  have hc1 : Fintype.card (Option φ) + 1 ≤ G^[3] b := by
    rw [Fintype.card_option]
    exact le_trans (by omega) hg2
  have hFifthPowerBound : (Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1) ≤ G^[5] b :=
    (hBounded2 4 b _ _ (hBounded2 3 b _ _ hc1 hgg).2.1 (lift hg2 (by norm_num))).2.1
  have hGStep : G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) ≤ G^[6] b :=
    (hBounded2 5 b _ _ hFifthPowerBound hFifthPowerBound).2.2.2.2.2
  have hNLe3 : N * (2 * (g + 1)) ≤ G^[6] b := by
    have h2g : 2 * (g + 1) ≤ G^[3] b := by
      have := (hBounded2 2 b (1 + 1) (g + 1) h2 hg1).2.1
      simpa [two_mul] using this
    exact lift (hBounded2 3 b N _ (lift hNBound (by norm_num)) h2g).2.1 (by norm_num)
  have hsum : G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) + N * (2 * (g + 1)) ≤
      G^[40] b :=
    lift (hBounded2 6 b _ _ hGStep hNLe3).1 (by norm_num)
  have hTPowAux5 :
      ((G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) + N * (2 * (g + 1)) : ℕ) :
      ℕ∞) <
      T.encard := lt_of_le_of_lt (by exact_mod_cast hsum) hCountBound
  obtain ⟨x', hxScale, hxQ, hxR⟩ := exists_points_eval_both_ne_zero P Ψ t T hNonzero (g * g) N
    (fun q p hq ha hp hNotDvd => exists_point_eval_both_ne_zero hV hR hCongr3 hDegreeOne Ψ hΨ T hPsiMem16 (g * g) N hTPowAux5 q p hq ha hp
        hNotDvd)
    (Fintype.card M) eqv.symm Q R' hQAux hRAux hQ hR'
  refine ⟨fun i => x' (eqv i), fun i => hxScale _, fun h hh => ?_, ?_⟩
  · rw [MvPolynomial.eval_rename, map_prod] at hxQ
    exact Finset.prod_ne_zero_iff.mp hxQ h hh
  · rw [MvPolynomial.eval_rename] at hxR
    exact hxR

end ArithmeticResults.Curves2
