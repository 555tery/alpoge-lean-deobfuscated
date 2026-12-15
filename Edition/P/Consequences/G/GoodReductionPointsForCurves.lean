/- Reading edition
Defines polynomial quotient representations of function field elements with degree bounds,
proves closure and value additivity facts, and shows that outside a small exceptional set
all reduction points satisfy the required chain condition.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.W.WronskiansAndEvaluationCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.GoodPointSelection
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section HeightEstimates13
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def DegreeQuotientRep (F : Type) [Field F] [Algebra F K] (t y : K) (n d : ℕ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe2 A n ∧ B.natDegree ≤ d ∧
    aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private theorem DegreeQuotientRep.mono {t y f : K} {n d n' d' : ℕ} (h : DegreeQuotientRep F t y n d f) (hn : n ≤ n') (hd
    : d ≤ d') :
    DegreeQuotientRep F t y n' d' f := by
  obtain ⟨A, B, hB, hA, hBAux, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hn, fun i => (hA.2 i).trans hn⟩, hBAux.trans hd, he⟩

private theorem degree_quotient_of_compatible [NumberField F] {t y f : K} {g : ℕ} {H : ℝ} (h : DegreeCompatible F t y g H f) :
    DegreeQuotientRep F t y g g f := by
  obtain ⟨A, B, hB, hA, hBAux, -, -, he⟩ := h
  exact ⟨A, B, hB, hA, hBAux, he⟩

private theorem ht_nonneg4 [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero3 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private theorem exists_degree_compatible_of_quotient_rep [NumberField F] {t y f : K} {g : ℕ} (h : DegreeQuotientRep F t y g g f) : ∃ H : ℝ,
    DegreeCompatible F t y g H f := by
  classical
  obtain ⟨A, B, hB, hA, hBAux, he⟩ := h
  set H : ℝ := (∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j)) +
    ∑ j ∈ B.support, ht (B.coeff j)
  have h1 : 0 ≤ ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg4 _
  have h2 : 0 ≤ ∑ j ∈ B.support, ht (B.coeff j) := Finset.sum_nonneg fun j _ => ht_nonneg4 _
  refine ⟨H, A, B, hB, hA, hBAux, fun i j => ?_, fun j => ?_, he⟩
  · by_cases hij : (A.coeff i).coeff j = 0
    · rw [hij, ht_zero3]; linarith
    · have hi : i ∈ A.support := by
        rw [Polynomial.mem_support_iff]; intro h0; rw [h0] at hij; exact hij (coeff_zero j)
      have hj : j ∈ (A.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have := (Finset.single_le_sum (fun j _ => ht_nonneg4 ((A.coeff i).coeff j)) hj).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j))
          (fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg4 _) hi)
      linarith
  · by_cases hj : B.coeff j = 0
    · rw [hj, ht_zero3]; linarith
    · have := Finset.single_le_sum (fun j _ => ht_nonneg4 (B.coeff j))
          (Polynomial.mem_support_iff.mpr hj)
      linarith

private theorem degree_quotient_zero (t y : K) (n d : ℕ) : DegreeQuotientRep F t y n d 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, by simp⟩

private theorem DegreeQuotientRep.add {t y a b : K} {n n₁ n₂ d₁ d₂ : ℕ} (ha : DegreeQuotientRep F t y n₁ d₁ a)
    (hb : DegreeQuotientRep F t y n₂ d₂ b) (h₁ : n₁ + d₂ ≤ n) (h₂ : n₂ + d₁ ≤ n) :
    DegreeQuotientRep F t y n (d₁ + d₂) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hd₁, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hd₂, he₂⟩ := hb
  refine ⟨C B₂ * A₁ + C B₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hA₁.1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at he₁ he₂ ⊢
    linear_combination (aeval t B₂) * he₁ + (aeval t B₁) * he₂

private theorem DegreeQuotientRep.const_mul_pow_mul {t y f : K} {n d : ℕ} (h : DegreeQuotientRep F t y n d f) (c : F) (j : ℕ)
    :
    DegreeQuotientRep F t y (n + j) d (algebraMap F K c * t ^ j * f) := by
  obtain ⟨A, B, hB, hA, hBAux, he⟩ := h
  refine ⟨C (C c * X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, hBAux, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    exact natDegree_mul_le.trans (by have := hA.2 i; have := natDegree_C_mul_X_pow_le c j; omega)
  · simp only [eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he ⊢
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination (algebraMap F K c * t ^ j) * he

private theorem degree_quotient_finset_sum {ι : Type} (s : Finset ι) (t y : K) (f : ι → K) {n₀ d₀ : ℕ}
    (h : ∀ i ∈ s, DegreeQuotientRep F t y n₀ d₀ (f i)) :
    DegreeQuotientRep F t y (n₀ + s.card * d₀) (s.card * d₀) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_quotient_zero (F := F) t y n₀ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := DegreeQuotientRep.add h1 h2 (n := n₀ + (s.card + 1) * d₀) (by nlinarith) (by nlinarith)
    convert this using 1
    ring

private theorem encard_biUnion_le_sum {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private theorem value_add2 [NumberField F] (hVLoc : PlaceResidueProperties) (O : points2 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    residueValue O (a + b) = residueValue O a + residueValue O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hVLoc F K).1 O
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

private theorem value_mul5 [NumberField F] (hVLoc : PlaceResidueProperties) (O : points2 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    residueValue O (a * b) = residueValue O a * residueValue O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hVLoc F K).1 O
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

private theorem value_linear_combination [NumberField F] (hVLoc : PlaceResidueProperties) (O : points2 F K) {ι : Type} (s :
    Finset ι) (c : ι → F)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O.1) :
    residueValue O (∑ i ∈ s, algebraMap F K (c i) * f i) = ∑ i ∈ s, c i * residueValue O (f i) := by
  classical
  have hc : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hVLoc F K).1 O |>.elim fun φ h => h.2.1 0
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ O.1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add2 hVLoc O
      (mul_mem (hc _) (hf a (Finset.mem_insert_self a s)))
      (Subring.sum_mem _ fun i hi => mul_mem (hc _) (hs i hi)), ih hs,
      value_mul5 hVLoc O (hc _) (hf a (Finset.mem_insert_self a s))]
    obtain ⟨φ, -, hWitness, -⟩ := (hVLoc F K).1 O
    rw [hWitness]

private theorem zero_value_points_encard_le [NumberField F] (hFAux : DifferentialBasisProperties) {G : ℕ → ℕ} (hComparison2 : FunctionArithmeticAndValueBounds G)
    {𝓑 : IntegralBasisData F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : BoundedSmoothModel 𝓑 P₁ y g₂ H₁)
    (c : 𝓑.Index2 → F) (hc : c ≠ 0) :
    {O : points2 F K | residueValue O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0}.encard ≤ G ((g₂ + 2) ^ 2) :=
        by
  classical
  set f := ∑ b, algebraMap F K (c b) * 𝓑.s b
  have hfNeZero2 : f ≠ 0 := by
    intro h0
    apply hc
    have hli := (hFAux F K 𝓑).1
    rw [Fintype.linearIndependent_iff] at hli
    funext b
    refine hli c ?_ b
    simpa [f, Algebra.smul_def] using h0
  have hPointwise : ∀ b ∈ (Finset.univ : Finset 𝓑.Index2),
      DegreeQuotientRep F 𝓑.t y (2 * g₂) g₂ (algebraMap F K (c b) * 𝓑.s b) := by
    intro b _
    have h := (degree_quotient_of_compatible (hS.basis b.1).2).const_mul_pow_mul (c b) (b.2 : ℕ)
    have hj : (b.2 : ℕ) ≤ g₂ := by have := b.2.2; have := hS.hSuccDegreeLePow b.1; omega
    have h' := h.mono (n' := 2 * g₂) (d' := g₂) (by omega) le_rfl
    simpa [IntegralBasisData.s, mul_assoc] using h'
  have hsum := degree_quotient_finset_sum Finset.univ 𝓑.t y _ hPointwise
  have hcard : (Finset.univ : Finset 𝓑.Index2).card ≤ g₂ := hS.card_le
  have hR := hsum.mono (n' := (g₂ + 2) ^ 2) (d' := (g₂ + 2) ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨jetNorm, hHeightAux17⟩ := exists_degree_compatible_of_quotient_rep hR
  set H' := max H₁ jetNorm
  have hTenBound : DegreeCompatible F 𝓑.t y ((g₂ + 2) ^ 2) H' f := by
    obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := hHeightAux17
    exact ⟨A, B, hB, hA, hBAux, fun i j => (hAH i j).trans (le_max_right _ _),
      fun j => (hB8 j).trans (le_max_right _ _), he⟩
  have hdeg : DegreeLe2 P₁ ((g₂ + 2) ^ 2) :=
    ⟨hS.degree.1.trans (by nlinarith), fun i => (hS.degree.2 i).trans (by nlinarith)⟩
  have hL := ((hComparison2 F K P₁ 𝓑.t y 𝓑.D ((g₂ + 2) ^ 2) H' hS.model 𝓑.hTrans4 hdeg
    (hS.height_le.trans (le_max_left _ _))).2 f f hTenBound hTenBound).2.1 hfNeZero2
  exact (Set.encard_le_encard fun O hO => Or.inl hO).trans hL

end HeightEstimates13

section Points
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]


private theorem ht_one2 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem height_nonneg13 (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg4 _

private theorem value_zero2 (hVLoc : PlaceResidueProperties) (O : points2 F K) : residueValue O 0 = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := (hVLoc F K).1 O
  have := hφ 0
  simpa using this.symm

omit [NumberField F] in
private theorem mem_of_value_ne_zero {O : points2 F K} {f : K} (h : residueValue O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [residueValue, hf])

private theorem encard_biUnion_le_card_mul {ι α : Type} (s : Finset ι) (A : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ s, (A i).encard ≤ c) : (⋃ i ∈ s, A i).encard ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

private theorem encard_union_le_add {α : Type} {s t : Set α} {a b : ℕ∞} (hs : s.encard ≤ a)
    (ht : t.encard ≤ b) : (s ∪ t).encard ≤ a + b :=
  (Set.encard_union_le s t).trans (add_le_add hs ht)

omit [NumberField F] [Field K] [Algebra F K] in
private theorem det_nat_degree_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F[X]) {b :
    ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * b := by simp

omit [NumberField F] in
private theorem trace_basis_mul_eq_table (𝓑 : IntegralBasisData F K) (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) * aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' 0) := by
  have hgen : ∀ p : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = aeval 𝓑.t p :=
    fun p => by rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.atZero, mul_one, ← hgen, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
        Fintype.card_fin,
      nsmul_eq_mul]
  · intro a _ ha
    rw [← hgen, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.trace_pow_eq a ha, smul_zero]
  · simp

private theorem det_table_zero_ne_zero (𝓑 : IntegralBasisData F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set ψ := (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯).toRingHom
  have hM : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map ψ := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_basis_mul_eq_table]
    simp [ψ, Matrix.smul_apply]
  rw [Algebra.discr_def, hM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
      map_zero,
    mul_zero]

def ShiftChainCondition (𝓑 : IntegralBasisData F K) (y t₀ y₀ : K) (A H₁ : ℝ) (O : points2 F K) : Prop :=
  (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (residueValue O 𝓑.t) ≠ 0 ∧
  (∀ e ≤ Fintype.card 𝓑.Index2, residueValue O 𝓑.t ≠ (e : ℕ)) ∧
  (∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1) ∧
  ht (residueValue O y) ≤ A * (1 + H₁ + ht (residueValue O 𝓑.t)) ∧
  (∀ l, ht (residueValue O (𝓑.ω l)) ≤ A * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) ∧
    ht (residueValue O (𝓑.dual l)) ≤ A * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y))) ∧
  ht (residueValue O 𝓑.t) ≤ A * (1 + H₁ + ht (residueValue O t₀)) ∧
  ht (residueValue O t₀) ≤ A * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) ∧
  ht (residueValue O y₀) ≤ A * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y))

theorem exists_small_error_set_chain_condition (hVLoc : PlaceResidueProperties) {G : ℕ → ℕ} (hComparison2 : FunctionArithmeticAndValueBounds G)
    (hC : IsCurveFunctionField F K) {𝓑 : IntegralBasisData F K} {P₁ : F[X][X]} {y t₀ y₀ : K} {g₂ : ℕ} {H₁ : ℝ}
    (hS : BoundedSmoothModel 𝓑 P₁ y g₂ H₁) (ht₀ : DegreeCompatible F 𝓑.t y g₂ H₁ t₀) (hy₀ : DegreeCompatible F 𝓑.t y g₂ H₁ y₀)
    (hStepError : Transcendental F t₀) (hG : 1 ≤ G g₂) :
    ∃ errorSubspace : Set (points2 F K), errorSubspace.encard ≤ ((8 * g₂ ^ 3 + 8) * G g₂ : ℕ) ∧
      ∀ O ∉ errorSubspace, ShiftChainCondition 𝓑 y t₀ y₀ (G g₂) H₁ O := by
  classical
  have hfd : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hm : 𝓑.m + 1 ≤ g₂ := by
    rw [← hrank, ← hS.model.natDegree_eq]; exact hS.degree.1
  have hH₁ : 0 ≤ H₁ := (height_nonneg13 P₁).trans hS.height_le
  have hPair2 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ H₁ := by
    rintro x (rfl | rfl)
    · rw [ht_zero3]; exact hH₁
    · rw [ht_one2]; exact hH₁
  have hGSq2 : DegreeCompatible F 𝓑.t y g₂ H₁ 𝓑.t := by
    refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => hPair2 _ ?_, fun j => hPair2
        _ ?_, by simp⟩
    · rw [coeff_C]; split_ifs <;> simp; omega
    · rw [coeff_C]; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  have hR3 : DegreeCompatible F 𝓑.t y g₂ H₁ y := by
    refine ⟨X, 1, one_ne_zero, ⟨by simp; omega, fun i => ?_⟩, by simp, fun i j => hPair2 _ ?_, fun j
        => hPair2 _ ?_, by simp⟩
    · rw [coeff_X]; split_ifs <;> simp
    · rw [coeff_X]; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  obtain ⟨hSumNonneg3, hGrowthAux3⟩ := hComparison2 F K P₁ 𝓑.t y 𝓑.D g₂ H₁ hS.model 𝓑.hTrans4 hS.degree hS.height_le
  have b2 : ∀ a, DegreeCompatible F 𝓑.t y g₂ H₁ a → a ≠ 0 → ∃ S : Set (points2 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      residueValue O a ≠ 0 ∧ ht (residueValue O a) ≤ G g₂ * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) := by
    intro a ha ha0
    refine ⟨_, (hGrowthAux3 a a ha ha).2.1 ha0, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using hO
  have first_index_card_le_two_pow_T : ∀ a b, DegreeCompatible F 𝓑.t y g₂ H₁ a → DegreeCompatible F 𝓑.t y g₂ H₁ b → 𝓑.D a ≠ 0 → ∃ S : Set (points2 F K),
      S.encard ≤ G g₂ ∧ ∀ O ∉ S, ht (residueValue O b) ≤ G g₂ * (1 + H₁ + ht (residueValue O a)) := by
    intro a b ha hb hEvalNe
    refine ⟨_, (hGrowthAux3 a b ha hb).2.2 hEvalNe, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using hO
  have hFiberSum : ∀ c : F, {O : points2 F K | residueValue O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := fun c =>
    ((hVLoc F K).2 𝓑.t 𝓑.transcendental hfd c).trans (by rw [hrank]; exact_mod_cast (by omega))
  have hDtNe2 : 𝓑.D t₀ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := RatioDerivativeReduction.mem_base_of_deriv_eq_zero hC 𝓑 h
    exact hStepError (hc ▸ isAlgebraic_algebraMap c)
  have htZeroNe : t₀ ≠ 0 := by
    rintro rfl; exact hStepError isAlgebraic_zero
  obtain ⟨firstIndices, hFirstCard, hFirstSpec8⟩ := first_index_card_le_two_pow_T _ _ hGSq2 hR3 (by rw [𝓑.hTrans4]; exact one_ne_zero)
  obtain ⟨secondIndices, hSecondCard, hSecondSpec5⟩ := first_index_card_le_two_pow_T _ _ ht₀ hGSq2 hDtNe2
  obtain ⟨tags2, hTagCapacity, hTagSpec2⟩ := b2 _ ht₀ htZeroNe
  obtain ⟨exceptionalSet2, hExceptionalCard, hOutsideExceptional⟩ : ∃ S : Set (points2 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      ht (residueValue O y₀) ≤ G g₂ * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) := by
    by_cases hy0 : y₀ = 0
    · refine ⟨∅, by simp, fun O _ => ?_⟩
      rw [hy0, value_zero2 hVLoc, ht_zero3]
      exact mul_nonneg (Nat.cast_nonneg _)
        (by linarith [ht_nonneg4 (residueValue O 𝓑.t), ht_nonneg4 (residueValue O y)])
    · obtain ⟨S, h1, h2⟩ := b2 y₀ hy₀ hy0
      exact ⟨S, h1, fun O hO => (h2 O hO).2⟩
  have hω : ∀ l, ∃ S : Set (points2 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, residueValue O (𝓑.ω l) ≠ 0 ∧
      ht (residueValue O (𝓑.ω l)) ≤ G g₂ * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) :=
    fun l => b2 _ (hS.basis l).1 (𝓑.ω.ne_zero l)
  have hd : ∀ l, ∃ S : Set (points2 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, residueValue O (𝓑.dual l) ≠ 0 ∧
      ht (residueValue O (𝓑.dual l)) ≤ G g₂ * (1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) := by
    intro l
    refine b2 _ (hS.basis l).2 fun h => ?_
    have := 𝓑.trace_dualBasis_mul l l
    simp [h] at this
  choose omegaBad hOmegaCard hOmegaGood using hω
  choose isBoundedDatum hSd hDerivativeGood using hd
  set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hPEq9
  have hp : p ≠ 0 := det_table_zero_ne_zero 𝓑
  have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₂) := by
    refine (det_nat_degree_le _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
    simp only [Matrix.of_apply]
    by_cases h : 𝓑.table l l' 0 = 0
    · simp [h]
    · have := 𝓑.tableBound l l' 0 h
      have := hS.hSuccDegreeLePow l
      have := hS.hSuccDegreeLePow l'
      omega
  set rootFibres := ⋃ c ∈ p.roots.toFinset, {O : points2 F K | residueValue O 𝓑.t = c}
  set excludedPoints := ⋃ e ∈ Finset.range (Fintype.card 𝓑.Index2 + 1), {O : points2 F K | residueValue O 𝓑.t = ((e :
      ℕ) : F)}
  set S0 := {O : points2 F K | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  refine ⟨S0 ∪ firstIndices ∪ (⋃ l ∈ Finset.univ, omegaBad l) ∪ (⋃ l ∈ Finset.univ, isBoundedDatum l) ∪ secondIndices ∪ tags2 ∪ exceptionalSet2 ∪ rootFibres
      ∪ excludedPoints,
    ?_, fun O hO => ?_⟩
  · have hCardBound5 : Fintype.card 𝓑.Index2 ≤ g₂ := hS.card_le
    have hroots : p.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g₂) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpdeg)
    have e1 := encard_biUnion_le_card_mul Finset.univ omegaBad _ fun l _ => hOmegaCard l
    have e2 := encard_biUnion_le_card_mul Finset.univ isBoundedDatum _ fun l _ => hSd l
    have e3 := encard_biUnion_le_card_mul p.roots.toFinset (fun c => {O : points2 F K | residueValue O 𝓑.t = c})
        _
      fun c _ => hFiberSum c
    have hEstimate12 := encard_biUnion_le_card_mul (Finset.range (Fintype.card 𝓑.Index2 + 1))
      (fun e => {O : points2 F K | residueValue O 𝓑.t = ((e : ℕ) : F)}) _ fun e _ => hFiberSum _
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at e1 e2 hEstimate12
    have imported_bound_spec := encard_union_le_add (encard_union_le_add (encard_union_le_add (encard_union_le_add
      (encard_union_le_add (encard_union_le_add (encard_union_le_add (encard_union_le_add hSumNonneg3
          hFirstCard) e1) e2)
        hSecondCard) hTagCapacity) hExceptionalCard) e3) hEstimate12
    refine imported_bound_spec.trans ?_
    have hEstimate20 : G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.Index2 + 1) * (2 * g₂) ≤ (8 * g₂ ^ 3 + 8)
            * G g₂ := by
      have h1 : p.roots.toFinset.card * (2 * g₂) ≤ (𝓑.m + 1) * (2 * g₂) * (2 * g₂) :=
        Nat.mul_le_mul_right _ hroots
      have h2 : (𝓑.m + 1) * (2 * g₂) * (2 * g₂) ≤ 4 * g₂ ^ 3 := by
        have := Nat.mul_le_mul_right (4 * g₂ * g₂) hm
        nlinarith
      have h3 : (Fintype.card 𝓑.Index2 + 1) * (2 * g₂) ≤ (g₂ + 1) * (2 * g₂) := Nat.mul_le_mul_right
          _ (by omega)
      have h4 : (𝓑.m + 1) * G g₂ ≤ g₂ * G g₂ := Nat.mul_le_mul_right _ hm
      have hg1 : 1 ≤ g₂ := by omega
      have h5 : g₂ ≤ g₂ ^ 3 := by nlinarith
      have hGrowthEstimate8 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ 6 * g₂ ^ 3 + 3 := by
        rcases Nat.lt_or_ge g₂ 2 with h | h
        · interval_cases g₂; norm_num
        · have h' : g₂ + 1 ≤ g₂ * g₂ := by nlinarith
          have h'' : (g₂ + 1) * g₂ ≤ g₂ * g₂ * g₂ := Nat.mul_le_mul_right _ h'
          nlinarith
      have h6 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ (6 * g₂ ^ 3 + 3) * G g₂ :=
        hGrowthEstimate8.trans (Nat.le_mul_of_pos_right _ hG)
      have h7 : g₂ * G g₂ ≤ g₂ ^ 3 * G g₂ := Nat.mul_le_mul_right _ h5
      nlinarith
    calc _ = (((G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.Index2 + 1) * (2 * g₂) : ℕ)) : ℕ∞) := by
            push_cast; ring
      _ ≤ _ := by exact_mod_cast hEstimate20
  · simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hy⟩, hOmega⟩, hd'⟩, hτ⟩, hPos12⟩, hy0⟩, hDetAux4⟩, hint⟩ := hO
    have hOutsideOmega : ∀ l, O ∉ omegaBad l := fun l h => hOmega (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have hdAux4 : ∀ l, O ∉ isBoundedDatum l := fun l h => hd' (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have hAtZero : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := by
      by_contra h; exact h0 h
    refine ⟨hAtZero.2.2, fun h => hDetAux4 (Set.mem_iUnion₂.mpr ⟨residueValue O 𝓑.t, ?_, rfl⟩), fun e he h => hint
      (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr (by omega), h⟩), ?_, hFirstSpec8 O hy, fun l =>
      ⟨(hOmegaGood l O (hOutsideOmega l)).2, (hDerivativeGood l O (hdAux4 l)).2⟩, hSecondSpec5 O hτ, (hTagSpec2 O hPos12).2, hOutsideExceptional O hy0⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
    · rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact hAtZero.1
      · exact hAtZero.2.1
      · exact mem_of_value_ne_zero (hOmegaGood l O (hOutsideOmega l)).1
      · exact mem_of_value_ne_zero (hDerivativeGood l O (hdAux4 l)).1

theorem exists_admissible_point_family (hVLoc : PlaceResidueProperties) (hFAux : DifferentialBasisProperties) {G : ℕ → ℕ} (hComparison2 : FunctionArithmeticAndValueBounds G)
    {𝓑 : IntegralBasisData F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : BoundedSmoothModel 𝓑 P₁ y g₂ H₁)
    (T : Set (points2 F K))
    (hmem : ∀ O ∈ T, ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1)
    (hNonconst2 : ∀ O ∈ T, ∀ e ≤ Fintype.card 𝓑.Index2, residueValue O 𝓑.t ≠ (e : ℕ))
    (hcard : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∃ q : 𝓑.Index2 → points2 F K, (∀ j, q j ∈ T) ∧ IsAdmissiblePointFamily 𝓑 q := by
  classical
  have hFiberSum : ∀ c : F, {O : points2 F K | residueValue O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := by
    intro c
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have hr : finrank F⟮𝓑.t⟯ K ≤ g₂ := by rw [← hS.model.natDegree_eq]; exact hS.degree.1
    exact ((hVLoc F K).2 𝓑.t 𝓑.transcendental hfin c).trans (Nat.cast_le.mpr (by omega))
  set tValue : points2 F K → F := fun O => residueValue O 𝓑.t with hValuation
  have hW : ((G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (tValue '' T).encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hFinite4 : (tValue '' T).Finite := Set.finite_of_encard_le_coe hle
    have hsub : T ⊆ ⋃ c ∈ hFinite4.toFinset, {O : points2 F K | residueValue O 𝓑.t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨tValue O, ⟨O, hO, rfl⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans (encard_biUnion_le_sum _ _)
    have h2 : ∑ c ∈ hFinite4.toFinset, {O : points2 F K | residueValue O 𝓑.t = c}.encard ≤
        hFinite4.toFinset.card • ((2 * g₂ : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun c _ => hFiberSum
            c
    have h3 : (hFinite4.toFinset.card : ℕ∞) ≤ (G ((g₂ + 2) ^ 2) : ℕ) := by
      rw [← hFinite4.encard_eq_coe_toFinset_card]; exact hle
    have h4 : hFinite4.toFinset.card * (2 * g₂) ≤ 2 * g₂ * G ((g₂ + 2) ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by exact_mod_cast h3)
    have h5 : T.encard ≤ ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) := by
      refine (h1.trans h2).trans ?_
      rw [nsmul_eq_mul]
      exact_mod_cast h4
    exact absurd (hcard.trans_le h5) (lt_irrefl _)
  obtain ⟨W', hWSubset4, hWCard⟩ := Set.exists_subset_encard_eq
    (k := ((G ((g₂ + 2) ^ 2) + 1 : ℕ) : ℕ∞)) (by push_cast; exact Order.add_one_le_of_lt hW)
  have hWFinite : W'.Finite := Set.finite_of_encard_eq_coe hWCard
  have : Nonempty (points2 F K) := by
    obtain ⟨O, -⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hcard).ne'
    exact ⟨O⟩
  set σ : F → points2 F K := Function.invFunOn tValue T
  have hσ : ∀ c ∈ W', σ c ∈ T ∧ residueValue (σ c) 𝓑.t = c := by
    intro c hc
    obtain ⟨O, hO, hSphere⟩ := hWSubset4 hc
    exact ⟨Function.invFunOn_mem ⟨O, hO, hSphere⟩, Function.invFunOn_eq ⟨O, hO, hSphere⟩⟩
  have hsMem2 : ∀ O ∈ T, ∀ b, 𝓑.s b ∈ O.1 := by
    intro O hO b
    exact mul_mem (pow_mem (hmem O hO _ (Or.inl rfl)) _)
      (hmem O hO _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩))))
  set r : W' → (𝓑.Index2 → F) := fun c b => residueValue (σ c.1) (𝓑.s b)
  have hSpan : Submodule.span F (Set.range r) = ⊤ := by
    by_contra hNonzero
    obtain ⟨φ, hPhiNonneg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNonzero)
    set c : 𝓑.Index2 → F := fun b => φ (fun j => if b = j then 1 else 0)
    have hφ : ∀ v, φ v = ∑ b, c b * v b := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hc : c ≠ 0 := by
      intro h0
      apply hPhiNonneg
      ext v
      simp [hφ, h0]
    have hz : σ '' W' ⊆ {O : points2 F K | residueValue O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have h0 : φ (r ⟨w, hw⟩) = 0 := hle (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [hφ] at h0
      change residueValue (σ w) (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0
      rw [value_linear_combination hVLoc _ _ _ _ fun b _ => hsMem2 _ (hσ w hw).1 b]
      exact h0
    have hinj : Set.InjOn σ W' := by
      intro a ha b hb hab
      rw [← (hσ a ha).2, ← (hσ b hb).2, hab]
    have h1 := (Set.encard_le_encard hz).trans (zero_value_points_encard_le hFAux hComparison2 hS c hc)
    rw [hinj.encard_image, hWCard] at h1
    have : G ((g₂ + 2) ^ 2) + 1 ≤ G ((g₂ + 2) ^ 2) := by exact_mod_cast h1
    omega
  obtain ⟨κ, a, ha, hSpanEq22, hli⟩ := exists_linearIndependent' F r
  have : Finite W' := hWFinite.to_subtype
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let basis7 := Module.Basis.mk hli (by rw [hSpanEq22, hSpan])
  have hIndexCardLe : Fintype.card κ = Fintype.card 𝓑.Index2 := by
    rw [← Module.finrank_eq_card_basis basis7, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ 𝓑.Index2 := Fintype.equivOfCardEq hIndexCardLe
  refine ⟨fun j => σ (a (e.symm j)).1, fun j => (hσ _ (a (e.symm j)).2).1, ?_, fun j => hNonconst2 _
      (hσ _ (a (e.symm j)).2).1, ?_⟩
  · intro i j hij
    simp only at hij
    rw [(hσ _ (a (e.symm i)).2).2, (hσ _ (a (e.symm j)).2).2] at hij
    exact e.symm.injective (ha (Subtype.ext hij))
  · have hrows : LinearIndependent F (Matrix.of fun j b => residueValue (σ (a (e.symm j)).1) (𝓑.s b)).row
        :=
      hli.comp e.symm e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
        hrows)).ne_zero

end Points

end ArithmeticResults.Curves2.GoodPointSelection
